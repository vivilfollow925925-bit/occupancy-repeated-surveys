import Mathlib

/-! Three visits at a randomly selected site. All weights belong to the
positive part of the law. Unoccupied sites contribute zero to every moment
used here. A mass cap is imposed only for the probability statements. -/
namespace Occupancy

noncomputable section
open Finset

/-- The lower certificate uses b = 1. The upper certificate uses b = a. -/
def cubic (b t p : ℝ) : ℝ := 1 - (1 - p / b) * (1 - p / t)^2

def trial (b t x y z : ℝ) : ℝ :=
  (x - 2 * (y - b * x) / t + (z - b * y) / t^2) / b

theorem cubic_zero (b t : ℝ) : cubic b t 0 = 0 := by simp [cubic]

theorem cubic_lower (s p : ℝ) (hp : p ≤ 1) : cubic 1 s p ≤ 1 := by
  simp only [cubic, div_one]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg _))

theorem cubic_high {a p : ℝ} (t : ℝ) (ha : 0 < a) (hp : a ≤ p) :
    1 ≤ cubic a t p := by
  have h : 1 ≤ p / a := (le_div_iff₀ ha).mpr (by simpa)
  exact (le_sub_self_iff _).mpr (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (sq_nonneg _))

/-- The factor squared is at most one, even at the limiting t = a/2. -/
theorem cubic_low {a p t : ℝ} (hp : 0 < p) (hpa : p < a) (ht : a / 2 ≤ t) :
    0 < cubic a t p := by
  have ha := hp.trans hpa
  have ht' : 0 < t := by linarith
  have h₁ : 0 < p / a := div_pos hp ha
  have h₂ : p / a < 1 := (div_lt_iff ha).mpr (by simpa)
  have h₃ : p / t < 2 := (div_lt_iff ht').mpr (by linarith)
  have h₄ : (1 - p / t)^2 ≤ 1 := by
    nlinarith [mul_nonneg (div_pos hp ht').le (sub_nonneg.mpr h₃.le)]
  exact sub_pos.mpr (lt_of_le_of_lt
    (mul_le_of_le_one_right (sub_nonneg.mpr h₂.le) h₄) (sub_lt_self _ h₁))

/-- The cubic written in the first three observed moments. -/
theorem trial_lower (s x y z : ℝ) :
    trial 1 s x y z = x + 2 * (x - y) / s - (y - z) / s^2 := by
  unfold trial
  ring

variable {ι : Type*} [Fintype ι]

def mass (w : ι → ℝ) : ℝ := ∑ i, w i
def moment (p w : ι → ℝ) (k : ℕ) : ℝ := ∑ i, w i * p i ^ k
def lowMass (a : ℝ) (p w : ι → ℝ) : ℝ := ∑ i, if p i < a then w i else 0

def Soft (a η : ℝ) (p w : ι → ℝ) : Prop :=
  (∀ i, 0 < p i ∧ p i ≤ 1 ∧ 0 ≤ w i) ∧ mass w ≤ 1 ∧ lowMass a p w ≤ η * mass w

variable {a b s t η x y z : ℝ} {p w : ι → ℝ}

theorem sum_cubic (p w : ι → ℝ) (hb : 0 < b) (t : ℝ) :
    ∑ i, w i * cubic b t (p i) =
      trial b t (moment p w 1) (moment p w 2) (moment p w 3) := by
  have h (u v : ℝ) : v * cubic b t u =
      (1 / b + 2 / t) * (v * u^1) -
      (2 / b / t + 1 / t^2) * (v * u^2) + (1 / b / t^2) * (v * u^3) := by
    unfold cubic
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold moment trial
  ring_nf
  rw [mul_inv_cancel₀ hb.ne']
  ring

theorem lower_bound (s : ℝ) (hp : ∀ i, p i ≤ 1) (hw : ∀ i, 0 ≤ w i) :
    trial 1 s (moment p w 1) (moment p w 2) (moment p w 3) ≤ mass w := by
  rw [← sum_cubic p w zero_lt_one s]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (cubic_lower s _ (hp i))

private theorem low_cost (ha : 0 < a) (ht : a / 2 ≤ t)
    {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    v - v * cubic a t u ≤ if u < a then v else 0 := by
  split
  · next h => exact sub_le_self _ (mul_nonneg hv (cubic_low hu h ht).le)
  · next h => exact sub_nonpos.mpr (le_mul_of_one_le_right hv (cubic_high t ha (le_of_not_gt h)))

theorem upper_cost (ha : 0 < a) (ht : a / 2 ≤ t) (hp : ∀ i, 0 < p i)
    (hw : ∀ i, 0 ≤ w i) :
    mass w - trial a t (moment p w 1) (moment p w 2) (moment p w 3) ≤ lowMass a p w := by
  rw [← sum_cubic p w ha t, mass, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => low_cost ha ht (hp i) (hw i)

theorem soft_interval (ha : 0 < a) (hη : η < 1) (s : ℝ)
    (ht : a / 2 ≤ t) (h : Soft a η p w) :
    mass w ∈ Set.Icc
      (trial 1 s (moment p w 1) (moment p w 2) (moment p w 3))
      (min 1 (trial a t (moment p w 1) (moment p w 2) (moment p w 3) / (1 - η))) := by
  have hw := fun i => (h.1 i).2.2
  refine ⟨lower_bound s (fun i => (h.1 i).2.1) hw, le_min h.2.1 ?_⟩
  apply (le_div_iff₀ (sub_pos.mpr hη)).mpr
  linarith [(upper_cost ha ht (fun i => (h.1 i).1) hw).trans h.2.2]

/-- For positive occupancy and positive slack the uncapped endpoint is
excluded. If the cap binds strictly, this theorem does not exclude one. -/
theorem strict_upper (ha : 0 < a) (hη : 0 < η) (ht : a / 2 ≤ t)
    (h : Soft a η p w) (hm : 0 < mass w) :
    (1 - η) * mass w < trial a t (moment p w 1) (moment p w 2) (moment p w 3) := by
  have hw := fun i => (h.1 i).2.2
  have hp := fun i => (h.1 i).1
  by_cases he : lowMass a p w = 0
  · linarith [upper_cost ha ht hp hw, mul_pos hη hm]
  have hs : mass w - trial a t (moment p w 1) (moment p w 2) (moment p w 3)
      < lowMass a p w := by
    rw [← sum_cubic p w ha t, mass, ← Finset.sum_sub_distrib]
    unfold lowMass at he ⊢
    apply Finset.sum_lt_sum (fun i _ => low_cost ha ht (hp i) (hw i))
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    refine ⟨i, hi, ?_⟩
    by_cases hi' : p i < a
    · rw [if_pos hi'] at hne ⊢
      exact sub_lt_self _ (mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hne))
        (cubic_low (hp i) hi' ht))
    · simp [hi'] at hne
  linarith [hs.trans_le h.2.2]

/-- Hard representatives allow total mass above one, as in the
unconstrained moment optimization problem. -/
def Hard (a x y z M : ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (p w : α → ℝ),
    (∀ i, a ≤ p i ∧ p i ≤ 1 ∧ 0 ≤ w i) ∧
    moment p w 1 = x ∧ moment p w 2 = y ∧ moment p w 3 = z ∧ mass w = M

variable {M N u v : ℝ}

theorem hard_bounds (ha : 0 < a) (s t : ℝ) (h : Hard a x y z M) :
    trial 1 s x y z ≤ M ∧ M ≤ trial a t x y z := by
  obtain ⟨α, _, p, w, hd, rfl, rfl, rfl, rfl⟩ := h
  have hw := fun i => (hd i).2.2
  refine ⟨lower_bound s (fun i => (hd i).2.1) hw, ?_⟩
  rw [← sum_cubic p w ha t]
  exact Finset.sum_le_sum fun i _ =>
    le_mul_of_one_le_right (hw i) (cubic_high t ha (hd i).1)

theorem hard_mix (hM : Hard a x y z M) (hN : Hard a x y z N)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Hard a x y z ((1-q)*M + q*N) := by
  obtain ⟨α, _, p, w, hp, hx, hy, hz, hm⟩ := hM
  obtain ⟨β, _, r, d, hr, hx', hy', hz', hn⟩ := hN
  let P : α ⊕ β → ℝ := Sum.elim p r
  let W : α ⊕ β → ℝ := Sum.elim (fun i => (1-q)*w i) (fun j => q*d j)
  have hmom (k : ℕ) : moment P W k = (1-q)*moment p w k + q*moment r d k := by
    unfold moment
    rw [Fintype.sum_sum_type]
    simp only [P, W, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum]
  refine ⟨α ⊕ β, inferInstance, P, W, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact ⟨(hp i).1, (hp i).2.1, mul_nonneg (sub_nonneg.mpr hq') (hp i).2.2⟩
    · exact ⟨(hr j).1, (hr j).2.1, mul_nonneg hq (hr j).2.2⟩
  · rw [hmom, hx, hx']; ring
  · rw [hmom, hy, hy']; ring
  · rw [hmom, hz, hz']; ring
  · rw [← hm, ← hn]
    unfold mass
    rw [Fintype.sum_sum_type]
    simp only [W, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]

theorem hard_between (hM : Hard a x y z M) (hN : Hard a x y z N)
    {r : ℝ} (hr : r ∈ Set.Icc M N) : Hard a x y z r := by
  rcases hr with ⟨h₁, h₂⟩
  rcases (h₁.trans h₂).eq_or_lt with e | h
  · rwa [show r = M by linarith]
  have hd := sub_pos.mpr h
  have hq := div_nonneg (sub_nonneg.mpr h₁) hd.le
  have hq' : (r-M)/(N-M) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : (1-(r-M)/(N-M))*M + (r-M)/(N-M)*N = r := by
    field_simp [hd.ne']
    ring
  rw [← he]
  exact hard_mix hM hN hq hq'

def leftWt (u v x y : ℝ) : ℝ := (v*x-y) / (u*(v-u))
def rightWt (u v x y : ℝ) : ℝ := (y-u*x) / (v*(v-u))

/-- A general two-node quadrature rule, including its cubic relation. -/
theorem two_nodes (hu : 0 < u) (huv : u < v) (ha : a ≤ u) (hv : v ≤ 1)
    (hl : 0 ≤ leftWt u v x y) (hr : 0 ≤ rightWt u v x y)
    (hz : z = (u+v)*y-u*v*x) :
    Hard a x y z (leftWt u v x y + rightWt u v x y) := by
  refine ⟨Fin 2, inferInstance, ![u, v], ![leftWt u v x y, rightWt u v x y],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨ha, huv.le.trans hv, hl⟩
    · exact ⟨ha.trans huv.le, hv, hr⟩
  · simp [moment, Fin.sum_univ_two, leftWt, rightWt]
    field_simp [hu.ne', (hu.trans huv).ne', (sub_pos.mpr huv).ne']
    ring
  · simp [moment, Fin.sum_univ_two, leftWt, rightWt]
    field_simp [hu.ne', (hu.trans huv).ne', (sub_pos.mpr huv).ne']
    ring
  · rw [hz]
    simp [moment, Fin.sum_univ_two, leftWt, rightWt]
    field_simp [hu.ne', (hu.trans huv).ne', (sub_pos.mpr huv).ne']
    ring
  · simp [mass, Fin.sum_univ_two]

def L (x y z : ℝ) : ℝ := x + (x-y)^2 / (y-z)
def U (a x y z : ℝ) : ℝ := (x - (y-a*x)^2 / (z-a*y)) / a

private theorem ratio_contact (hb : 0 < b) (ht : 0 < t)
    (hd : y-b*x ≠ 0) (he : z-b*y = t*(y-b*x)) :
    trial b t x y z = U b x y z ∧
    trial b t x y z = ((b+t)*x-y)/(b*t) := by
  unfold trial U
  rw [he]
  constructor
  · field_simp [hb.ne', ht.ne', hd]
    ring
  · field_simp [hb.ne', ht.ne']
    ring

private theorem weights_sum (hu : 0 < u) (huv : u < v) (x y : ℝ) :
    leftWt u v x y + rightWt u v x y = ((u+v)*x-y)/(u*v) := by
  unfold leftWt rightWt
  field_simp [hu.ne', (hu.trans huv).ne', (sub_pos.mpr huv).ne']
  ring

theorem endpoint_values (ha : 0 < a) (hxy : y < x) (hay : a*x < y)
    (hs : s = (y-z)/(x-y)) (ht : t = (z-a*y)/(y-a*x))
    (hs₀ : a ≤ s) (hs₁ : s < 1) (ht₀ : a < t) :
    (trial 1 s x y z = L x y z ∧ trial a t x y z = U a x y z) ∧
    (leftWt s 1 x y + rightWt s 1 x y = L x y z ∧
     leftWt a t x y + rightWt a t x y = U a x y z) := by
  have es := (eq_div_iff (sub_pos.mpr hxy).ne').mp hs
  have et := (eq_div_iff (sub_pos.mpr hay).ne').mp ht
  have hs' := ha.trans_le hs₀
  have e₁ : z-1*y = s*(y-1*x) := by linarith
  have hsC := ratio_contact zero_lt_one hs' (by linarith : y-1*x ≠ 0) e₁
  have htC := ratio_contact ha (ha.trans ht₀) (sub_pos.mpr hay).ne' et.symm
  have eL : U 1 x y z = L x y z := by
    unfold L U
    rw [one_mul, one_mul, div_one, show y-x = -(x-y) by ring,
        show z-y = -(y-z) by ring, neg_sq, div_neg, sub_neg_eq_add]
  refine ⟨⟨hsC.1.trans eL, htC.1⟩, ?_, ?_⟩
  · rw [weights_sum hs' hs₁, ← eL, ← hsC.1, hsC.2, add_comm s 1, mul_comm s 1]
  · rw [weights_sum ha ht₀, ← htC.1, htC.2]

/-- Full uncapped range for finite positive measures, not merely bounds.
No probability cap on the lower witness is needed for this version. -/
theorem sharp_hard (ha : 0 < a) (hxy : y < x) (hay : a*x < y)
    (hs : s = (y-z)/(x-y)) (ht : t = (z-a*y)/(y-a*x))
    (hs₀ : a ≤ s) (hs₁ : s < 1) (ht₀ : a < t) (ht₁ : t ≤ 1)
    (hsl : 0 ≤ leftWt s 1 x y) (hsr : 0 ≤ rightWt s 1 x y)
    (htl : 0 ≤ leftWt a t x y) (htr : 0 ≤ rightWt a t x y) :
    Hard a x y z M ↔ M ∈ Set.Icc (L x y z) (U a x y z) := by
  obtain ⟨⟨hl, hu⟩, hL, hU⟩ := endpoint_values ha hxy hay hs ht hs₀ hs₁ ht₀
  constructor
  · intro h
    rw [← hl, ← hu]
    exact hard_bounds ha s t h
  · intro h
    have es := (eq_div_iff (sub_pos.mpr hxy).ne').mp hs
    have et := (eq_div_iff (sub_pos.mpr hay).ne').mp ht
    apply hard_between _ _ h
    · rw [← hL]
      exact two_nodes (ha.trans_le hs₀) hs₁ hs₀ le_rfl hsl hsr (by linarith)
    · rw [← hU]
      exact two_nodes ha ht₀ le_rfl ht₁ htl htr (by linarith)

/-- The same endpoint expressions bound soft models even if one of the
proposed quadrature rules fails the weight sign test. -/
theorem soft_endpoints (ha : 0 < a) (hxy : y < x) (hay : a*x < y)
    (hs : s = (y-z)/(x-y)) (ht : t = (z-a*y)/(y-a*x))
    (hs₀ : a ≤ s) (hs₁ : s < 1) (ht₀ : a < t)
    (hη : η < 1) (h : Soft a η p w)
    (hx : moment p w 1 = x) (hy : moment p w 2 = y) (hz : moment p w 3 = z) :
    mass w ∈ Set.Icc (L x y z) (min 1 (U a x y z / (1-η))) := by
  have he := (endpoint_values ha hxy hay hs ht hs₀ hs₁ ht₀).1
  have H := soft_interval ha hη s (show a / 2 ≤ t by linarith) h
  rwa [hx, hy, hz, he.1, he.2] at H

/-- Finite laws with a cap, including zero-weight bookkeeping nodes. -/
def Feasible (a η x y z M : ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (p w : α → ℝ),
    Soft a η p w ∧ moment p w 1 = x ∧ moment p w 2 = y ∧ moment p w 3 = z ∧ mass w = M

theorem feasible_zero (ha : 0 < a) (ha' : a < 1) :
    Feasible a 0 x y z M ↔ Hard a x y z M ∧ M ≤ 1 := by
  constructor
  · rintro ⟨α, _, p, w, h, rfl, rfl, rfl, rfl⟩
    have hlow := h.2.2
    rw [zero_mul] at hlow
    have hnn (i : α) (_ : i ∈ Finset.univ) : (0 : ℝ) ≤ if p i < a then w i else 0 := by
      split
      · exact (h.1 i).2.2
      · exact le_rfl
    have he : lowMass a p w = 0 := le_antisymm hlow (Finset.sum_nonneg hnn)
    have hw := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp he
    let q (i : α) := if p i < a then 1 else p i
    have hq (k : ℕ) : moment q w k = moment p w k := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hl : p i < a
      · have hz := hw i hi
        rw [if_pos hl] at hz
        simp [hz]
      · simp [q, hl]
    refine ⟨⟨α, inferInstance, q, w, ?_, hq 1, hq 2, hq 3, rfl⟩, h.2.1⟩
    intro i
    by_cases hl : p i < a
    · simp only [q, if_pos hl]
      exact ⟨by linarith [(h.1 i).2.1], le_rfl, (h.1 i).2.2⟩
    · simp only [q, if_neg hl]
      exact ⟨le_of_not_gt hl, (h.1 i).2⟩
  · rintro ⟨⟨α, _, p, w, h, rfl, rfl, rfl, rfl⟩, hm⟩
    refine ⟨α, inferInstance, p, w, ⟨fun i => ⟨ha.trans_le (h i).1, (h i).2⟩,
      hm, ?_⟩, rfl, rfl, rfl, rfl⟩
    simp [lowMass, fun i => not_lt.mpr (h i).1]

theorem sharp_capped (ha : 0 < a) (ha' : a < 1) (hxy : y < x) (hay : a*x < y)
    (hs : s = (y-z)/(x-y)) (ht : t = (z-a*y)/(y-a*x))
    (hs₀ : a ≤ s) (hs₁ : s < 1) (ht₀ : a < t) (ht₁ : t ≤ 1)
    (hsl : 0 ≤ leftWt s 1 x y) (hsr : 0 ≤ rightWt s 1 x y)
    (htl : 0 ≤ leftWt a t x y) (htr : 0 ≤ rightWt a t x y) :
    Feasible a 0 x y z M ↔ M ∈ Set.Icc (L x y z) (min 1 (U a x y z)) := by
  rw [feasible_zero ha ha', sharp_hard ha hxy hay hs ht hs₀ hs₁ ht₀ ht₁ hsl hsr htl htr]
  simp only [Set.mem_Icc, le_min_iff]
  tauto

/-- A degenerate law. No threshold assumption is used. -/
theorem singleton {c : ℝ} (hc : 0 < c) (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 ≤ w i)
    (he : moment p w 3 - 2*c*moment p w 2 + c^2*moment p w 1 = 0) :
    (∀ i, 0 < w i → p i = c) ∧ mass w = moment p w 1 / c := by
  have hsum : ∑ i, w i * p i * (p i - c)^2 = 0 := by
    rw [← he]
    unfold moment
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (hw i) (hp i).le) (sq_nonneg (p i - c)))).mp hsum
  have hpt (i : ι) (hi : 0 < w i) : p i = c := by
    by_contra hne
    exact (mul_pos (mul_pos hi (hp i)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).ne'
      (hzero i (Finset.mem_univ i))
  refine ⟨hpt, (eq_div_iff hc.ne').mpr ?_⟩
  rw [mass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases (hw i).eq_or_lt with h | h
  · simp [← h]
  · simp [hpt i h]

/-! The global diameter for three visits. The four hard extremal nodes
are a, (1+3a)/4, (3+a)/4 and 1. -/
def loNode (a : ℝ) : ℝ := (1+3*a)/4
def hiNode (a : ℝ) : ℝ := (3+a)/4
def ratio (a : ℝ) : ℝ := a * hiNode a ^ 2 / loNode a ^ 2
def gap (a η : ℝ) : ℝ := η + (1-η) * ((1-a)^3 / (1+3*a)^2)

private theorem nodes (ha' : a < 1) :
    a < loNode a ∧ loNode a < hiNode a ∧ hiNode a < 1 := by
  unfold loNode hiNode
  constructor
  · linarith
  constructor <;> linarith

theorem ratio_identity (ha : 0 < a) :
    1 - ratio a = (1-a)^3 / (1+3*a)^2 := by
  have hd : 0 < 1+3*a := by positivity
  unfold ratio loNode hiNode
  field_simp [hd.ne']
  ring

theorem balance (ha : 0 < a) (x y z : ℝ) :
    trial 1 (loNode a) x y z = ratio a * trial a (hiNode a) x y z := by
  have hs : 0 < loNode a := by unfold loNode; positivity
  have ht : 0 < hiNode a := by unfold hiNode; positivity
  unfold ratio trial
  field_simp [ha.ne', hs.ne', ht.ne']
  unfold loNode hiNode
  ring

private theorem gap_one_side (ha : 0 < a) (ha' : a < 1)
    (hη : 0 ≤ η) (hη' : η < 1)
    (hM : Feasible a η x y z M) (hN : Feasible a η x y z N) :
    M - N ≤ gap a η ∧ (0 < η → M - N < gap a η) := by
  obtain ⟨α, _, p, w, h, rfl, rfl, rfl, rfl⟩ := hM
  obtain ⟨β, _, q, v, h', ex, ey, ez, rfl⟩ := hN
  obtain ⟨hl, ht, _⟩ := nodes ha'
  have hs := ha.trans hl
  have hh := hs.trans ht
  have ht' : a/2 ≤ hiNode a := by linarith
  have hr : 0 < ratio a := by unfold ratio; positivity
  have hg : 0 ≤ gap a η := by
    have h₁ := sub_pos.mpr ha'
    have h₂ := sub_pos.mpr hη'
    unfold gap
    positivity
  have hid : gap a η = 1 - ratio a * (1-η) := by
    rw [gap, ← ratio_identity ha]
    ring
  have hlo := lower_bound (loNode a) (fun i => (h'.1 i).2.1) (fun i => (h'.1 i).2.2)
  rw [ex, ey, ez, balance ha] at hlo
  have hu := upper_cost ha ht' (fun i => (h.1 i).1) (fun i => (h.1 i).2.2)
  have hweak : (1-η)*mass w ≤ trial a (hiNode a)
      (moment p w 1) (moment p w 2) (moment p w 3) := by linarith [h.2.2]
  have hcap := mul_le_of_le_one_right hg h.2.1
  rw [hid] at hcap ⊢
  constructor
  · linarith [(mul_le_mul_of_nonneg_left hweak hr.le).trans hlo]
  · intro he
    rcases lt_or_ge 0 (mass w) with hm | hm
    · have hu' := strict_upper ha he ht' h hm
      linarith [(mul_lt_mul_of_pos_left hu' hr).trans_le hlo]
    · have hv : 0 ≤ mass v := Finset.sum_nonneg (fun i _ => (h'.1 i).2.2)
      have hg' : 0 < gap a η := by
        have h₁ := sub_pos.mpr ha'
        have h₂ := sub_pos.mpr hη'
        unfold gap
        positivity
      rw [hid] at hg'
      linarith

/-- Without any hard-compatibility requirement. Strictness concerns each
pair, not a bound away from the supremum uniformly over pairs. -/
theorem global_upper (ha : 0 < a) (ha' : a < 1)
    (hη : 0 ≤ η) (hη' : η < 1)
    (hM : Feasible a η x y z M) (hN : Feasible a η x y z N) :
    |M - N| ≤ gap a η ∧ (0 < η → |M - N| < gap a η) := by
  have h := gap_one_side ha ha' hη hη' hM hN
  have k := gap_one_side ha ha' hη hη' hN hM
  exact ⟨abs_sub_le_iff.mpr ⟨h.1, k.1⟩, fun e => abs_sub_lt_iff.mpr ⟨h.2 e, k.2 e⟩⟩

/-- Both laws have the same three positive moments. Their weights come
from alternating signs at the four extremal nodes. -/
theorem global_hard_attained (ha : 0 < a) (ha' : a < 1) :
    ∃ x y z N : ℝ, Feasible a 0 x y z 1 ∧ Feasible a 0 x y z N ∧
      1 - N = gap a 0 := by
  obtain ⟨hl, ht, ht'⟩ := nodes ha'
  have hs := ha.trans hl
  have hh := hs.trans ht
  let D := a * hiNode a / (hiNode a + 2*a)
  have hd : 0 < D := by dsimp only [D]; positivity
  have hden : 0 < hiNode a + 2*a := by positivity
  have hsum : D / a + 2 * D / hiNode a = 1 := by
    dsimp only [D]
    field_simp [ha.ne', hh.ne', hden.ne']
    ring
  have hsum' : 2 * D / loNode a + D = ratio a := by
    dsimp only [D, ratio]
    field_simp [hs.ne', hden.ne']
    unfold hiNode loNode
    ring
  refine ⟨3*D, D*(a+2*hiNode a), D*(a^2+2*hiNode a^2), ratio a, ?_, ?_, ?_⟩
  · refine ⟨Fin 2, inferInstance, ![a, hiNode a], ![D/a, 2*D/hiNode a],
      ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨ha, ha'.le, div_nonneg hd.le ha.le⟩
      · exact ⟨hh, ht'.le, div_nonneg (by positivity) hh.le⟩
    · simpa [mass, Fin.sum_univ_two] using hsum.le
    · simp [lowMass, Fin.sum_univ_two, not_lt.mpr (hl.trans ht).le]
    · simp [moment, Fin.sum_univ_two]
      field_simp [ha.ne', hh.ne']
      ring
    · simp [moment, Fin.sum_univ_two]
      field_simp [ha.ne', hh.ne']
      ring
    · simp [moment, Fin.sum_univ_two]
      field_simp [ha.ne', hh.ne']
      ring
    · simpa [mass, Fin.sum_univ_two] using hsum
  · refine ⟨Fin 2, inferInstance, ![loNode a, 1], ![2*D/loNode a, D],
      ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨hs, (ht.trans ht').le, div_nonneg (by positivity) hs.le⟩
      · exact ⟨zero_lt_one, le_rfl, hd.le⟩
    · have hr : ratio a ≤ 1 := by
        apply sub_nonneg.mp
        rw [ratio_identity ha]
        have := sub_pos.mpr ha'
        positivity
      simpa [mass, Fin.sum_univ_two] using hsum'.trans_le hr
    · simp [lowMass, Fin.sum_univ_two, not_lt.mpr hl.le, not_lt.mpr ha'.le]
    · simp [moment, Fin.sum_univ_two]
      field_simp [hs.ne']
      ring
    · simp [moment, Fin.sum_univ_two]
      field_simp [hs.ne']
      unfold loNode hiNode
      ring
    · simp [moment, Fin.sum_univ_two]
      field_simp [hs.ne']
      unfold loNode hiNode
      ring
    · simpa [mass, Fin.sum_univ_two] using hsum'
  · simp [gap, ratio_identity ha]

/-! Two finite-experiment ingredients of the minimax lower bound.
These statements do not assert the asymptotic rate. -/

def tv (P Q : ι → ℝ) : ℝ := (∑ i, |P i - Q i|) / 2
def error (P d : ι → ℝ) (ψ : ℝ) : ℝ := ∑ i, P i * |d i - ψ|

theorem overlap {P Q : ι → ℝ} (hp : mass P = 1) (hq : mass Q = 1) :
    ∑ i, min (P i) (Q i) = 1 - tv P Q := by
  have he : ∑ i, (P i + Q i - |P i - Q i|) = ∑ i, 2 * min (P i) (Q i) := by
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (P i) (Q i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at he
  unfold mass at hp hq
  unfold tv
  linarith

theorem two_point_risk {P Q : ι → ℝ} (hp : mass P = 1) (hq : mass Q = 1)
    (hp' : ∀ i, 0 ≤ P i) (hq' : ∀ i, 0 ≤ Q i) (d : ι → ℝ) (u v : ℝ) :
    |u - v| * (1 - tv P Q) / 2 ≤ max (error P d u) (error Q d v) := by
  have he : |u-v| * (1 - tv P Q) ≤ error P d u + error Q d v := by
    rw [← overlap hp hq, Finset.mul_sum, error, error, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := abs_sub_le u (d i) v
    rw [abs_sub_comm u (d i)] at h
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left h (le_min (hp' i) (hq' i))).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  linarith [le_max_left (error P d u) (error Q d v),
    le_max_right (error P d u) (error Q d v)]

/-- After mixing the rare component of occupancy r with the common atom
at one, the conditional rare fraction is at most the mixture weight.
This remains valid at weight one because r is strictly positive. -/
theorem rare_fraction {r q : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 < 1-q+q*r ∧ q*r/(1-q+q*r) ≤ q := by
  have hd : 0 < 1-q+q*r := by
    rcases hq'.eq_or_lt with e | h
    · rw [e]; simpa using hr
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg hq hr.le)
  refine ⟨hd, (div_le_iff₀ hd).mpr ?_⟩
  linarith [mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hq')) (sub_nonneg.mpr hr')]
end
end Occupancy

#print axioms Occupancy.cubic_zero
#print axioms Occupancy.cubic_lower
#print axioms Occupancy.cubic_high
#print axioms Occupancy.cubic_low
#print axioms Occupancy.trial_lower
#print axioms Occupancy.sum_cubic
#print axioms Occupancy.lower_bound
#print axioms Occupancy.upper_cost
#print axioms Occupancy.soft_interval
#print axioms Occupancy.strict_upper
#print axioms Occupancy.hard_bounds
#print axioms Occupancy.hard_mix
#print axioms Occupancy.hard_between
#print axioms Occupancy.two_nodes
#print axioms Occupancy.endpoint_values
#print axioms Occupancy.sharp_hard
#print axioms Occupancy.soft_endpoints
#print axioms Occupancy.feasible_zero
#print axioms Occupancy.sharp_capped
#print axioms Occupancy.singleton
#print axioms Occupancy.ratio_identity
#print axioms Occupancy.balance
#print axioms Occupancy.global_upper
#print axioms Occupancy.global_hard_attained
#print axioms Occupancy.overlap
#print axioms Occupancy.two_point_risk
#print axioms Occupancy.rare_fraction