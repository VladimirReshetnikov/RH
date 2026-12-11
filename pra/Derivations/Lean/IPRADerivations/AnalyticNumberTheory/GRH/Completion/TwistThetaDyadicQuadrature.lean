import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper
import IPRADerivations.Core.BinderTactics

/-! Harmonic budgets at the actual left endpoints of the theta detector's
uniform grid. At a node (u=(K+i)/(TK)) of spacing (1/(TK)),
the factor (Delta/u) is exactly (1/(K+i)). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDyadicQuadrature

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem left_double (A F : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (S (monus (A*two) one) F) (S (monus A one) F+F) := by
  let P := monus A one
  have atA : Γ ⊢[PRAAx] A ≐ succ P := (eq_add_of_le hA).eqTrans (by ipra_ring)
  have endpoint : Γ ⊢[PRAAx] monus (A*two) one ≐ P+A := by
    refine (congrMonus (show Γ ⊢[PRAAx] A*two ≐ (P+A)+one by
      ipra_lc natEq atA) (.eqRefl one)).eqTrans ?_
    exact (congrMonus (.eqRefl _) (zero_add one).eqSymm).eqTrans
      ((monus_add_add (P+A) zero one).eqTrans (monus_zero _))
  have block := HarmonicUpper.block_up (Γ := Γ) A F P
  have q := Division.mul_quo_le (x := F) atA
  have read := congrAp2 (sumF hB) endpoint (.eqRefl F)
  exact le_congr read.eqSymm (.eqRefl _) <|
    le_trans block (add_le_add₂ (le_refl _) (le_congr
      (congrMul (.eqRefl A) (congrAp2 quoF (.eqRefl F) atA)) (.eqRefl F) q))

private def leftDyadic (A F m : PTm n) : Fm PTm n :=
  le one A ⟶ le (S (monus (A*pw two m) one) F) (S (monus A one) F+m*F)

ipra_subst leftDyadic [subst_ap2]

/-- The rounded harmonic mass in `[A, A * 2^m)` is at most `m * F`.
The endpoints match the left rectangle grid exactly. -/
theorem left_harmonic_dyadic (A F m : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le (S (monus (A*pw two m) one) F) (S (monus A one) F+m*F) := by
  suffices h : Γ ⊢[PRAAx] leftDyadic A F m from h.impE hA
  ipra_qfind_at m with (leftDyadic (Syn.shift A) (Syn.shift F) (var 0))
    (by exact ⟨le_QF _ _, le_QF _ _⟩) [subst_leftDyadic]
  · ipra_enter [_positive] using [leftDyadic]
    have e := (congrMul (.eqRefl A) (pw_zero (Γ := Γ) two)).eqTrans (Common.mul_one_right A)
    have read := congrAp2 (sumF hB) (congrMonus e (.eqRefl one)) (.eqRefl F)
    ipra_le 0 with natEq read.wk
  · ipra_step [ih] using [subst_leftDyadic]
    ipra_enter [positive] with [ih] using [leftDyadic]
    let B := Syn.shift A*pw two (var 0)
    have positiveB := Common.one_le_mul (Syn.shift A) (pw two (var 0)) positive (pw_one_le Common.one_le_two _)
    have oneBand := left_double B (Syn.shift F) positiveB
    let Δ := le one (Syn.shift A) :: leftDyadic (Syn.shift A) (Syn.shift F) (var 0) :: Γ.map Fm.shift
    have growth : Δ ⊢[PRAAx] Syn.shift A*pw two (succ (var 0)) ≐ B*two := by
      exact (congrMul (.eqRefl _) (pw_succ two _)).eqTrans (by dsimp only [B]; ipra_ring)
    have read := congrAp2 (sumF hB) (congrMonus growth (.eqRefl one)) (.eqRefl (Syn.shift F))
    have previous := ih.impE positive
    let M := S (monus (Syn.shift A) one) (Syn.shift F)
    have regroup : Δ ⊢[PRAAx] M+var 0*Syn.shift F+Syn.shift F ≐ M+succ (var 0)*Syn.shift F := by
      ipra_ring
    exact le_congr read.eqSymm regroup (le_trans oneBand (add_le_add₂ previous (le_refl _)))

/-- The uniform-grid shell of (k) doublings at index (g). -/
def shellStart (K k g : PTm n) : PTm n := K*pw two (k*g)

ipra_subst shellStart [subst_ap2]

/-- The rounded harmonic mass of the uniform-grid shell. -/
def shellMass (K k F g : PTm n) : PTm n :=
  monus (S (monus (shellStart K k (succ g)) one) F) (S (monus (shellStart K k g) one) F)

ipra_subst shellMass [subst_ap2]

theorem shell_mass_bound (K k F g : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le (shellMass K k F g) (k*F) := by
  let A := shellStart K k g
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_mul K _ hK (pw_one_le Common.one_le_two _)
  have growth : Γ ⊢[PRAAx] shellStart K k (succ g) ≐ A*pw two k := by
    exact (congrMul (.eqRefl K)
      ((congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (pw_add two (k*g) k))).eqTrans (by dsimp only [A, shellStart]; ipra_ring)
  have read := congrAp2 (sumF hB) (congrMonus growth (.eqRefl one)) (.eqRefl F)
  exact Order.monus_le_of_le_add (le_congr read.eqSymm (.eqRefl _) (left_harmonic_dyadic A F k hA))

/-- The dyadic shell gives the exponent-cleared bound on the reciprocal
time at every node in that shell. With (T=W^k), (u=(K+i)/(TK))
and (K 2^{kg} le K+i), this is ((2^g)^k le W^k u). -/
theorem cleared_time_at_node (K k g W i : PTm n)
    (inShell : Γ ⊢[PRAAx] le (shellStart K k g) (K+i)) :
    Γ ⊢[PRAAx] le (pw (pw two g) k*(pw W k*K)) (pw W k*(K+i)) := by
  have shell := (congrAp2 powF (mul_comm (Γ := Γ) k g) (.eqRefl two)).eqTrans (pw_pow two g k).eqSymm
  exact le_congr (by dsimp only [shellStart]; ipra_lc 𝔞 K*𝔞 (pw W k)*natEq shell)
    (.eqRefl _) (mul_le_mul_left (pw W k) inShell)

#print axioms left_harmonic_dyadic
#print axioms shell_mass_bound
#print axioms cleared_time_at_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDyadicQuadrature
