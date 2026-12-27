"""Build the proof module in a fresh directory using a prebuilt Lean 4.11 mathlib.
Run python check.py --lean /path/to/lean --mathlib /path/to/mathlib4
With a Lake environment prepared, use lake env python check.py
"""
from pathlib import Path
import os, argparse, tempfile, subprocess, re, hashlib, shutil
ROOT=Path(__file__).resolve().parent
FILES=['Occupancy']
EXPECTED={
    'Occupancy.cubic_zero',
    'Occupancy.cubic_lower',
    'Occupancy.cubic_high',
    'Occupancy.cubic_low',
    'Occupancy.trial_lower',
    'Occupancy.sum_cubic',
    'Occupancy.lower_bound',
    'Occupancy.upper_cost',
    'Occupancy.soft_interval',
    'Occupancy.strict_upper',
    'Occupancy.hard_bounds',
    'Occupancy.hard_mix',
    'Occupancy.hard_between',
    'Occupancy.two_nodes',
    'Occupancy.endpoint_values',
    'Occupancy.sharp_hard',
    'Occupancy.soft_endpoints',
    'Occupancy.feasible_zero',
    'Occupancy.sharp_capped',
    'Occupancy.singleton',
    'Occupancy.ratio_identity',
    'Occupancy.balance',
    'Occupancy.global_upper',
    'Occupancy.global_hard_attained',
    'Occupancy.overlap',
    'Occupancy.two_point_risk',
    'Occupancy.rare_fraction',
}
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--mathlib',type=Path)
    args=parser.parse_args()
    # Absolute paths keep a Lake environment valid after changing working directory.
    lean=shutil.which(args.lean) or args.lean
    if args.mathlib:
        base=args.mathlib.resolve()/'.lake'
        search=[base/'build/lib']+sorted((base/'packages').glob('*/.lake/build/lib'))
    else:
        search=[Path(x).resolve() for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    if not search:raise SystemExit('Build mathlib first, then pass --mathlib or use lake env.')
    names=set()
    with tempfile.TemporaryDirectory(prefix='gradient-proof-') as d:
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([d,*map(str,search)]))
        def run(*cmd):
            p=subprocess.run([lean,'-j2',*cmd],env=env,cwd=d,capture_output=True)
            log=(p.stdout+p.stderr).decode('utf8','replace')
            if p.returncode or re.search(r'\b(error|warning):|sorryAx',log):raise RuntimeError(log)
            return log
        version=run('--version').strip()
        if '4.11.0' not in version:raise RuntimeError('Expected Lean 4.11.0, got '+version)
        print(version,flush=True)
        for stem in FILES:
            src=ROOT/'lean'/(stem+'.lean')
            data=src.read_bytes()
            if re.search(r'\b(axiom|sorry|admit|native_decide|unsafe)\b',data.decode('utf8')):
                raise ValueError(src.name)
            (Path(d)/src.name).write_bytes(data)
            log=run('-o',stem+'.olean',src.name)
            print(src.name,hashlib.sha256(data).hexdigest(),flush=True)
            for line in log.splitlines():
                if 'depends on axioms:' not in line:continue
                match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]",line.strip())
                if not match:raise ValueError(line)
                if not set(match[2].split(', ')).issubset({'propext','Classical.choice','Quot.sound'}):
                    raise ValueError(line)
                names.add(match[1])
                print(line)
        if EXPECTED!=names:raise ValueError(EXPECTED ^ names)
        print(f'PASS. {len(FILES)} modules, {len(names)} distinct declarations audited.')
if __name__=='__main__':main()
