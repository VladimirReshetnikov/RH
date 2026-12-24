import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.LatticeThresholdGap

/-! # Index-growing surface dilation scaling for lattice discrepancy bounds

In `LatticeCountComparison`, `sublattice` requires `dilationError M x S d (c*v) B`
with `B` independent of the sublattice index `c`. For degree `d ≥ 2`, the surface
boundary `(c*v)^{(d-1)/d}` grows with `c`, so no `c`-independent constant bounds
`surface (c*v) d / surface v d`.

Because `(d-1)/d < 1`, we prove the uniform linear-in-`c` bound
`surface (c*v) d ≤ c * 2^{d-1} * surface v d` for all `1 ≤ c, v, d` in iPRA.
Since `CosetDiscrepancy.subtable` cancels `c` across the `c` cosets, a uniform
surface dilation bound `dilationError M x S d w (B * surface w d)` at `w = c*v`
yields an index-independent `powerExcess` estimate at coefficient
`2 * h * (A + B * 2^{d-1} + J)` for all degrees `d ≥ 1` and all `c ≥ 1`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.LatticeCount

open_ipra
open LeanProofs.IPRA.Foundations
open CloseExtrema (close close_trans close_symm close_mono)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open BinaryDamping (powerExcess)
open ReciprocalThreshold (count)
open IntegerRoot (root bounds positive)

/-- For all `1 ≤ c, v, d`, the `d`-dimensional surface factor satisfies
`root(c*v, d)^{d-1} ≤ c * 2^{d-1} * root(v, d)^{d-1}`. -/
theorem surface_mul_le {n : ℕ} {Γ : List (Fm PTm n)} {c v d : PTm n}
    (hc : Γ ⊢[PRAAx] le one c) (hv : Γ ⊢[PRAAx] le one v) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (pw (root (c * v) d) (pred d))
      (c * pw two (pred d) * pw (root v d) (pred d)) := by
  have hR1 : Γ ⊢[PRAAx] le one (root v d) := positive hv hd
  have hsucc : Γ ⊢[PRAAx] le (succ (root v d)) (two * root v d) := by
    have hs := succ_eq_add_one (Γ := Γ) (root v d)
    exact le_congr hs.eqSymm (by ipra_ring) (add_le_add_left (root v d) hR1)
  have hv_le : Γ ⊢[PRAAx] le v (pw (two * root v d) d) :=
    le_trans (le_of_lt (bounds v hd).andE₂) (pw_le_pw d hsucc)
  have hcv : Γ ⊢[PRAAx] le (pw (root (c * v) d) d) (c * pw (two * root v d) d) :=
    le_trans (bounds (c * v) hd).andE₁ (mul_le_mul_left c hv_le)
  have hpred_le_d : Γ ⊢[PRAAx] le (pred d) d :=
    le_congr (.eqRefl _) (Common.pos_of_one_le hd).eqSymm
      (le_of_lt (Order.lt_succ_of_le (le_refl (pred d))))
  have hc_pow : Γ ⊢[PRAAx] le (pw c (pred d)) (pw c d) := pw_le_pw_exp hc hpred_le_d
  have hpow := pw_le_pw (pred d) hcv
  have hstep : Γ ⊢[PRAAx] le (pw (pw (root (c * v) d) (pred d)) d)
      (pw (c * pw two (pred d) * pw (root v d) (pred d)) d) :=
    le_trans (le_congr (by ipra_pow_eq) (by ipra_pow_eq) hpow)
      (le_congr (.eqRefl _) (by ipra_pow_eq)
        (mul_le_mul_right (pw (pw (two * root v d) (pred d)) d) hc_pow))
  exact LeanProofs.IPRA.PowerTactics.pt_le_of_pw_le_pw hd hstep

/-- For all `1 ≤ j, v, d`, the `d`-dimensional surface factor at `j^d * v` satisfies
`root(j^d * v, d)^{d-1} ≤ 2^{d-1} * j^{d-1} * root(v, d)^{d-1}`. -/
theorem surface_pow_mul_le {n : ℕ} {Γ : List (Fm PTm n)} {j v d : PTm n}
    (hv : Γ ⊢[PRAAx] le one v) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (pw (root (pw j d * v) d) (pred d))
      (pw two (pred d) * pw j (pred d) * pw (root v d) (pred d)) := by
  have hR1 : Γ ⊢[PRAAx] le one (root v d) := positive hv hd
  have hsucc : Γ ⊢[PRAAx] le (succ (root v d)) (two * root v d) := by
    have hs := succ_eq_add_one (Γ := Γ) (root v d)
    exact le_congr hs.eqSymm (by ipra_ring) (add_le_add_left (root v d) hR1)
  have hv_le : Γ ⊢[PRAAx] le v (pw (two * root v d) d) :=
    le_trans (le_of_lt (bounds v hd).andE₂) (pw_le_pw d hsucc)
  have hstep : Γ ⊢[PRAAx] le (pw (root (pw j d * v) d) d) (pw (two * j * root v d) d) :=
    le_trans (bounds (pw j d * v) hd).andE₁
      (le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_left (pw j d) hv_le))
  have hroot : Γ ⊢[PRAAx] le (root (pw j d * v) d) (two * j * root v d) :=
    LeanProofs.IPRA.PowerTactics.pt_le_of_pw_le_pw hd hstep
  exact le_trans (pw_le_pw (pred d) hroot) (le_congr (.eqRefl _) (by ipra_pow_eq) (le_refl _))

/-- Scaled coset cancellation: if `R` is within `c*A + c*B` of `c*U` and within `c*J`
of `c*V` with `1 ≤ c`, then `V` is within `A + B + J` of `U`. -/
theorem subtable_scaled {n : ℕ} {Γ : List (Fm PTm n)} {A B J c U V R : PTm n}
    (hc : Γ ⊢[PRAAx] le one c)
    (scale : Γ ⊢[PRAAx] close (c * A + c * B) R (c * U))
    (cosets : Γ ⊢[PRAAx] close (c * J) R (c * V)) :
    Γ ⊢[PRAAx] close (A + B + J) V U := by
  have h := close_trans (close_symm cosets) scale
  refine .andI (Common.mul_cancel_le hc ?_) (Common.mul_cancel_le hc ?_)
  · exact le_congr (.eqRefl _) (by ipra_ring) h.andE₁
  · exact le_congr (.eqRefl _) (by ipra_ring) h.andE₂

/-- Object-level rational volume-to-dilation surface comparison: if `Q * S_jw` is within
`Q * C * surface (j^d * w) d` of `P * (j^d * w)` and `Q * S_w` is within `Q * C * surface w d`
of `P * w` (`1 ≤ Q, d, w, j`), then `S_jw` is within `j^d * ((2^{d-1} + 1) * C * surface w d)`
of `j^d * S_w`. -/
theorem close_dilation_of_rational_surface {Γ : List (Fm PTm 1)}
    {P Q C d w j Sjw Sw : PTm 1}
    (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] le one w) (hj : Γ ⊢[PRAAx] le one j)
    (h1 : Γ ⊢[PRAAx] close (Q * C * surface (pw j d * w) d) (Q * Sjw) (P * (pw j d * w)))
    (h2 : Γ ⊢[PRAAx] close (Q * C * surface w d) (Q * Sw) (P * w)) :
    Γ ⊢[PRAAx] close (pw j d * ((pw two (pred d) + one) * C * surface w d)) Sjw (pw j d * Sw) := by
  have hsurf : Γ ⊢[PRAAx] le (surface (pw j d * w) d)
      (pw two (pred d) * pw j (pred d) * surface w d) :=
    surface_pow_mul_le (j := j) hw hd
  have h2s : Γ ⊢[PRAAx]
      close (pw j d * (Q * C * surface w d)) (pw j d * (Q * Sw)) (P * (pw j d * w)) :=
    .andI
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (pw j d) h2.andE₁))
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (pw j d) h2.andE₂))
  have hcomb := close_trans h1 (close_symm h2s)
  have hpred_d : Γ ⊢[PRAAx] le (pred d) d :=
    le_congr (.eqRefl (pred d)) (Common.pos_of_one_le hd).eqSymm
      (le_of_lt (Order.lt_succ_of_le (le_refl (pred d))))
  have hjpow : Γ ⊢[PRAAx] le (pw j (pred d)) (pw j d) := pw_le_pw_exp hj hpred_d
  have hjpow' : Γ ⊢[PRAAx] le (pw two (pred d) * pw j (pred d) * surface w d)
      (pw j d * (pw two (pred d) * surface w d)) :=
    le_congr (by dsimp only [surface]; ipra_ring) (by dsimp only [surface]; ipra_ring)
      (mul_le_mul_right (pw two (pred d) * surface w d) hjpow)
  have hs1 : Γ ⊢[PRAAx] le (surface (pw j d * w) d)
      (pw j d * (pw two (pred d) * surface w d)) := le_trans hsurf hjpow'
  have h1e : Γ ⊢[PRAAx] le (Q * C * surface (pw j d * w) d)
      (Q * (pw j d * (pw two (pred d) * C * surface w d))) :=
    le_congr (.eqRefl _) (by dsimp only [surface]; ipra_ring) (mul_le_mul_left (Q * C) hs1)
  have herr : Γ ⊢[PRAAx]
      le (Q * C * surface (pw j d * w) d + pw j d * (Q * C * surface w d))
        (Q * (pw j d * ((pw two (pred d) + one) * C * surface w d))) :=
    le_congr (.eqRefl _) (by dsimp only [surface]; ipra_ring)
      (add_le_add_right (pw j d * (Q * C * surface w d)) h1e)
  have htot := close_mono hcomb herr
  exact .andI
    (Common.mul_cancel_le hQ (le_congr (by ipra_ring) (by ipra_ring) htot.andE₁))
    (Common.mul_cancel_le hQ (le_congr (by ipra_ring) (by ipra_ring) htot.andE₂))

/-- A rational volume estimate `Q * S(z) ≈ P * z` with surface error `Q * C * surface z d`
for all `1 ≤ z` yields `dilationError M x S d w ((2^{d-1} + 1) * C * surface w d)`
at every `1 ≤ w`. -/
theorem dilationError_of_rational_surface {M : PRAModel} {x : M.V} {S : PTm 1 → PTm 1}
    {P Q C d w : PTm 1} (hQ : le one Q ∈ theory M x) (hd : le one d ∈ theory M x)
    (hw : le one w ∈ theory M x)
    (vol : ∀ z, le one z ∈ theory M x →
      close (Q * C * surface z d) (Q * S z) (P * z) ∈ theory M x) :
    dilationError M x S d w ((pw two (pred d) + one) * C * surface w d) := by
  intro j hj
  have hjw : le one (pw j d * w) ∈ theory M x := by
    ipra_derive [hj, hw]
    exact le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul (pw_one_le hj d) hw)
  have h1 := vol (pw j d * w) hjw
  have h2 := vol w hw
  ipra_derive [hQ, hd, hw, hj, h1, h2]
  exact close_dilation_of_rational_surface hQ hd hw hj h1 h2

/-- Sublattice whose dilation error at `c*v` scales naturally with `surface (c*v) d`. -/
def scaledSublattice (M : PRAModel) (x : M.V) (S : PTm 1 → PTm 1) (d v B J V : PTm 1) : Prop :=
  ∃ c, le one c ∈ theory M x ∧ dilationError M x S d (c * v) (B * surface (c * v) d) ∧
    partition M x c (S (c * v)) (fun t => close J t V ∈ theory M x)

theorem scaledSublattice.bound {M : PRAModel} {x : M.V} {S : PTm 1 → PTm 1}
    {d v A B J V : PTm 1}
    (part : scaledSublattice M x S d v B (J * surface v d) V)
    (base : dilationError M x S d v (A * surface v d))
    (mono : increasing M x S) (hd : le one d ∈ theory M x) (hv : le one v ∈ theory M x) :
    close ((A + B * pw two (pred d) + J) * surface v d) V (S v) ∈ theory M x := by
  obtain ⟨c, hc, full, cosets⟩ := part
  have hscale := base.at_index full mono hd hc
  have hsplit := cosets.bound (fun _ h => h)
  ipra_derive [hc, hv, hd, hscale, hsplit]
  have hsurf := surface_mul_le (c := c) (v := v) (d := d) hc hv hd
  have hB_le : _ ⊢[PRAAx] le (B * surface (c * v) d) (c * (B * pw two (pred d) * surface v d)) :=
    le_congr (.eqRefl _) (by dsimp only [surface]; ipra_ring) (mul_le_mul_left B hsurf)
  have hscale' : _ ⊢[PRAAx]
      close (c * (A * surface v d) + c * (B * pw two (pred d) * surface v d)) (S (c * v)) (c * S v) :=
    close_mono hscale (add_le_add_left (c * (A * surface v d)) hB_le)
  have hsplit' : _ ⊢[PRAAx] close (c * (J * surface v d)) (S (c * v)) (c * V) :=
    .andI
      (le_congr (.eqRefl _) (by ipra_ring) hsplit.andE₁)
      (le_congr (.eqRefl _) (by ipra_ring) hsplit.andE₂)
  exact close_mono (subtable_scaled hc hscale' hsplit') (le_congr (by ipra_ring) (.eqRefl _) (le_refl _))

/-- Union of `h` classes, each controlled by a `scaledSublattice` whose index may vary
arbitrarily across classes. -/
def scaledClassBlock (M : PRAModel) (x : M.V) (S : PTm 1 → PTm 1) (d v B J h V : PTm 1) : Prop :=
  partition M x h V (fun t => scaledSublattice M x S d v B J t)

theorem scaledClassBlock.bound {M : PRAModel} {x : M.V} {S : PTm 1 → PTm 1}
    {h d v A B J V : PTm 1}
    (block : scaledClassBlock M x S d v B (J * surface v d) h V)
    (base : dilationError M x S d v (A * surface v d))
    (mono : increasing M x S) (hd : le one d ∈ theory M x) (hv : le one v ∈ theory M x) :
    close (h * ((A + B * pw two (pred d) + J) * surface v d)) V (h * S v) ∈ theory M x :=
  partition.bound block (fun _ part => part.bound base mono hd hv)

theorem scaledClassBlock.compare {M : PRAModel} {x : M.V} {S : PTm 1 → PTm 1}
    {h d v A B J V W : PTm 1}
    (left : scaledClassBlock M x S d v B (J * surface v d) h V)
    (right : scaledClassBlock M x S d v B (J * surface v d) h W)
    (base : dilationError M x S d v (A * surface v d))
    (mono : increasing M x S) (hd : le one d ∈ theory M x) (hv : le one v ∈ theory M x) :
    close (two * h * (A + B * pw two (pred d) + J) * surface v d) V W ∈ theory M x := by
  ipra_derive [l := left.bound base mono hd hv, r := right.bound base mono hd hv]
  exact close_mono (close_trans l (close_symm r)) (le_congr (by ipra_ring) (.eqRefl _) (le_refl _))

/-- Family of counts at threshold `v` with index-growing sublattice surface errors. -/
def scaledFamily (M : PRAModel) (x : M.V) (d v H : PTm 1) (P : PTm 1 → Prop) : Prop :=
  ∃ S A B J h, increasing M x S ∧
    le (two * h * (A + B * pw two (pred d) + J)) H ∈ theory M x ∧
    dilationError M x S d v (A * surface v d) ∧
    ∀ t, P t → scaledClassBlock M x S d v B (J * surface v d) h t

theorem scaledFamily.power {M : PRAModel} {x : M.V} {d v H V W : PTm 1} {P : PTm 1 → Prop}
    (data : scaledFamily M x d v H P)
    (hd : le one d ∈ theory M x) (hv : le one v ∈ theory M x)
    (left : P V) (right : P W) :
    le (pw (monus V W) d) (pw H d * pw v (pred d)) ∈ theory M x := by
  obtain ⟨S, A, B, J, h, mono, cost, base, blocks⟩ := data
  ipra_derive [hd, cost, bound := (blocks V left).compare (blocks W right) base mono hd hv]
  exact boundary_power_of_close hd
    (close_mono bound (mul_le_mul_right (surface v d) cost))

/-- Threshold family with index-growing sublattice surface errors. -/
def scaledThresholdFamily (M : PRAModel) (x : M.V) (u : PTm 2) (K H d : PTm 1)
    (Q : PTm 2 → Prop) : Prop :=
  ∀ i, lt i K ∈ theory M x → ∀ v, le one v ∈ theory M x → lt v (inst2 u i (var 0)) ∈ theory M x →
    scaledFamily M x d v H (fun t => ∃ a, Q a ∧ t = count a u K (var 0) v)

theorem scaledThresholdFamily.power {M : PRAModel} {x : M.V} {a b u : PTm 2}
    {K H d : PTm 1} {Q : PTm 2 → Prop}
    (data : scaledThresholdFamily M x u K H d Q)
    (hd : le one d ∈ theory M x) (left : Q a) (right : Q b) :
    powerExcess M x u a b K H d := by
  intro i hi v hv low
  exact (data i hi v hv low).power hd hv ⟨a, left, rfl⟩ ⟨b, right, rfl⟩

end LeanProofs.IPRA.Analysis.LatticeCount
