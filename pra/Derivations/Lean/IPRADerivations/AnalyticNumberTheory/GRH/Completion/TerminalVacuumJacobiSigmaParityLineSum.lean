import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityLift

/-! Sum a row of two-term alternating forms with fixed multipliers and independent parameter codes. -/

set_option autoImplicit false
set_option maxHeartbeats 107000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityLineSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_refl cross_data_congr)
open GaussianNameRingLaws (negativeF negativeData negative_fast)
open GaussianNamedFiniteProductFamily (regularRows regular_at)
open GaussianNamedFiniteProductFamilyCongruence (equalRows)
open GaussianNamedFiniteSumFamily (nameF data regular)
open GaussianNamedFiniteSumFamilyCongruence (family_sum_cross)
open TerminalVacuumJacobiSigmaParityMinor (minorF minor)
open TerminalVacuumJacobiSigmaParityLinear (linearF linear subst_linear body body_at)
open TerminalVacuumJacobiSigmaParityLift (a b c d four subst_four get_a get_b get_c get_d
  liftRow lift_code lift_regular lift_sum point_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def terms (h f g : PR 2) (s t : PTm 2) (N p x y v w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ crossEquivalent h (linearF f g)
    (inst2 s (var 0) (Syn.shift p))
    (linear f g (inst2 t (var 0) (Syn.shift x)) (inst2 t (var 0) (Syn.shift y))
      (Syn.shift v) (Syn.shift w)))
ipra_subst terms [Syn.subst_shift,Syn.shift_subst]

theorem at_index (h f g : PR 2) (s t : PTm 2) (N p x y v w i : PTm n)
    (e : Γ ⊢[PRAAx] terms h f g s t N p x y v w) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] crossEquivalent h (linearF f g) (inst2 s i p)
      (linear f g (inst2 t i x) (inst2 t i y) v w) := by
  ipra_elim e at i with [hi] using [terms,subst_linear]

theorem linear_congr (f g : PR 2) {x y z w x' y' z' w' : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y')
    (hz : Γ ⊢[PRAAx] z ≐ z') (hw : Γ ⊢[PRAAx] w ≐ w') :
    Γ ⊢[PRAAx] linear f g x y z w ≐ linear f g x' y' z' w' := by
  ipra_congr (linear f g (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hx,hy,hz,hw] using [subst_linear]

private theorem recode (h f g : PR 2) (s t : PTm 2) (N p x y v w i : PTm n)
    (e : Γ ⊢[PRAAx] terms h f g s t N p x y v w) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] crossEquivalent h (linearF f g) (inst2 s i p)
      (inst2 (body f g (liftRow t a) (liftRow t b) c d) i (TerminalVacuumJacobiSigmaParityLift.four x y v w)) := by
  rw [body_at]
  have hx := lift_code (Γ := Γ) t _ i _ _ (get_a x y v w)
  have hy := lift_code (Γ := Γ) t _ i _ _ (get_b x y v w)
  have hz := linear_congr f g hx hy (get_c x y v w) (get_d x y v w)
  exact cross_data_congr _ _ _ _ _ _ (.eqRefl _) hz.eqSymm
    (at_index h f g s t N p x y v w i e hi)

theorem sum (h f g : PR 2) (s t : PTm 2) (N p x y v w : PTm n)
    (hx : Γ ⊢[PRAAx] regularRows f t N x) (hy : Γ ⊢[PRAAx] regularRows f t N y)
    (hv : Γ ⊢[PRAAx] pointCN g v) (hw : Γ ⊢[PRAAx] pointCN g w)
    (e : Γ ⊢[PRAAx] terms h f g s t N p x y v w) :
    Γ ⊢[PRAAx] crossEquivalent (nameF h s) (linearF (nameF f t) g)
      (data N p) (linear (nameF f t) g (data N x) (data N y) v w) := by
  have rows : Γ ⊢[PRAAx] equalRows h (linearF f g)
      s (body f g (liftRow t a) (liftRow t b) c d) N p (TerminalVacuumJacobiSigmaParityLift.four x y v w) := by
    unfold equalRows
    ipra_enter [hi] with [e] using [subst_terms,TerminalVacuumJacobiSigmaParityLift.subst_four]
    exact recode _ _ _ _ _ _ _ _ _ _ _ _ e hi
  have fx := get_a (Γ := Γ) x y v w
  have fy := get_b (Γ := Γ) x y v w
  have fv := get_c (Γ := Γ) x y v w
  have fw := get_d (Γ := Γ) x y v w
  have split := TerminalVacuumJacobiSigmaParityLinear.sum f g (liftRow t a) (liftRow t b) c d N _
    (lift_regular _ _ _ _ _ _ fx hx) (lift_regular _ _ _ _ _ _ fy hy)
    (point_congr _ fv.eqSymm hv) (point_congr _ fw.eqSymm hw)
  refine cross_trans _ _ _ _ _ _ (family_sum_cross _ _ _ _ _ _ _ rows)
    (cross_trans _ _ _ _ _ _ split ?_)
  have ax := lift_sum _ _ _ _ _ _ fx hx
  have ay := lift_sum _ _ _ _ _ _ fy hy
  have av := cross_data_congr _ _ _ _ _ _ fv.eqSymm (.eqRefl _) (cross_refl _ _ hv)
  have aw := cross_data_congr _ _ _ _ _ _ fw.eqSymm (.eqRefl _) (cross_refl _ _ hw)
  exact NameTactics.add_cross (NameTactics.multiply_cross ax av)
    (NameTactics.multiply_cross ay (NameTactics.negative_cross aw))

#print axioms at_index
#print axioms linear_congr
#print axioms sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityLineSum
