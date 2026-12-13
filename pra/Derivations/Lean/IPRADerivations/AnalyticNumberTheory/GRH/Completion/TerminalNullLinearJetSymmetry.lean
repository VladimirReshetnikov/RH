import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetCanonical

/-! On the requested homogeneous degree, transpose reduces to symmetry
of two divided-power coefficients. No factorial remains in this comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalGaussianRealPart (real_product)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply multiply_guard)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalSumConstants (multiply_one_right)
open GaussianRationalHorner (canonical subst_canonical)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divided_projection (a P K : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hp : Γ ⊢[PRAAx] canonical P)
    (hk : Γ ⊢[PRAAx] fstT K ≐ fstT (qmul (reciprocalWeight a) P)) :
    Γ ⊢[PRAAx] multiply (natCode a) (fstT K) ≐ fstT P := by
  have proj := hk.eqTrans ((congrFst (qmul_commutative _ _)).eqTrans
    ((real_product _ (inverseNat a)).eqTrans (multiply_commutative _ _)))
  refine (multiply_congr (.eqRefl _) proj).eqTrans ?_
  refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
  refine (multiply_congr (inverse_nat _ ha) (.eqRefl _)).eqTrans ?_
  exact (multiply_commutative _ _).eqTrans (multiply_one_right _ hp.andE₂.andE₁)

theorem dual_entry_of_divided (M t U d H i j K L : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j U) U ≐ d)
    (symm : Γ ⊢[PRAAx] fstT (exponentCoefficient K L j) ≐
      fstT (exponentCoefficient (dividedPrefix M t (succ d) H (degreeCounts (succ d) j U) U)
        (d*H) i)) :
    Γ ⊢[PRAAx] pullbackEntry d U K L j ≐ dualEntry M t U d H i j := by
  let A := degreeCounts (succ d) j U
  have hp := prefix_canonical (Γ := Γ) M t (succ d) H A U i
  ipra_rw [degree] at hp using [subst_canonical,subst_exponentCoefficient]
  have step := divided_coefficient M t (succ d) H A U d i degree
  have ok : Γ ⊢[PRAAx] homogeneousRow M t U (succ d) H j d ≐
      linearRow M t U (succ d) H j := sel_one (eqb_of_eq degree)
  unfold dualEntry
  ipra_rw [ok] using [subst_exponentCoefficient]
  exact divided_projection _ _ _ (multi_factorial_positive _ _) hp (symm.eqTrans (congrFst step))

#print axioms divided_projection
#print axioms dual_entry_of_divided

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
