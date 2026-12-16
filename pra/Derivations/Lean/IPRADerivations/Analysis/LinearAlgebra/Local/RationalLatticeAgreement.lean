import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeColumns


/-! # From digit agreement to integral differences in the common lattice -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open LeanProofs.IPRA.Foundations.ResidueWords (agree subst_agree recover)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralAdjugate (weight subst_weight)

namespace Family

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : Family} {i x y N q : PTm n}

theorem recover_point (hx : Γ ⊢[PRAAx] F.regular N x q) (hy : Γ ⊢[PRAAx] F.regular N y q)
    (common : Γ ⊢[PRAAx] F.aligned x y)
    (eq : Γ ⊢[PRAAx] agree F.labels N x y q) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] congruent (inst1 F.matrix x) (inst1 F.width x)
      (inst2 F.points i x) (inst2 F.points i y) := by
  have pos : Γ ⊢[PRAAx] le one q := le_trans hx.andE₂.andE₁ hx.andE₂.andE₂.andE₁
  have e := recover pos eq hi (below hx hi) (below hy hi)
  have c := (at_index F i x).eqSymm.eqTrans (e.eqTrans (at_index F i y))
  have pt := point hy.andE₂.andE₂.andE₂ hi
  ipra_rw [← common.andE₁,← common.andE₂] at c using [subst_code]
  ipra_rw [← common.andE₂] at pt using [subst_integerRect]
  exact collision hx.andE₁ hx.andE₂.andE₁ (point hx.andE₂.andE₂.andE₂ hi) pt c

theorem equivalent_of_agree (hx : Γ ⊢[PRAAx] F.regular N x q) (hy : Γ ⊢[PRAAx] F.regular N y q)
    (common : Γ ⊢[PRAAx] F.aligned x y) (eq : Γ ⊢[PRAAx] agree F.labels N x y q) :
    Γ ⊢[PRAAx] F.equivalent N x y := by
  unfold equivalent
  ipra_enter [hi] with [hx,hy,common,eq] using
    [subst_regular,subst_aligned,subst_agree,subst_inst1,subst_congruent]
  exact recover_point hx hy common eq hi

theorem at_column (h : Γ ⊢[PRAAx] F.equivalent N x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] congruent (inst1 F.matrix x) (inst1 F.width x)
      (inst2 F.points i x) (inst2 F.points i y) := by
  ipra_elim h at i with [hi] using [equivalent,subst_inst1,subst_congruent]

#print axioms equivalent_of_agree
#print axioms at_column

end Family
end LeanProofs.IPRA.Analysis.RationalCosetCode
