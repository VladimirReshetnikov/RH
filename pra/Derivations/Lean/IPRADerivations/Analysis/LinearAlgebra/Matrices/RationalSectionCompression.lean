import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratorCut
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanCompression
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanRetraction

/-! # Compressing a cut action through a section before averaging

If a retraction factors as `L = S e` for the line mean `e`, and `L V = I`
with `V L = e`, then `e` fixes the image of `V`. Consequently, for any
operator `U` commuting with `e`, restricting `U` via `(V, L)` agrees with
restricting `U` directly via `(V, S)` without forming the mean average. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalEqualizerTrace

open_ipra
open RationalCyclicAction (commutes commute_of_shift commute_mul flip)
open RationalDivision (positive_nonzero)
open RationalInvariantSubspace (restrict)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (powerTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G A T R S e c δ X V L H B P K U M m d i : PTm n}

theorem mean_fixes_inclusion
    (lv : Γ ⊢[PRAAx] matEq (matMul L V d m d) (identityMat d) d d)
    (vl : Γ ⊢[PRAAx] matEq (matMul V L m d m) e m m) :
    Γ ⊢[PRAAx] matEq (matMul e V m m d) V m d :=
  ipra_chain matEq_trans [
    matMul_congr_left V m m d (matEq_symm vl),
    matMul_assoc V L V m d m d,
    matMul_congr_right V m d d lv,
    matMul_id_right V m d]

theorem restrict_mean_eq_section
    (hl : Γ ⊢[PRAAx] matEq L (matMul S e d m m) d m)
    (ev : Γ ⊢[PRAAx] matEq (matMul e V m m d) V m d)
    (ue : Γ ⊢[PRAAx] commutes U e m) :
    Γ ⊢[PRAAx] matEq (restrict V L U m d) (restrict V S U m d) d d := by
  unfold restrict
  refine ipra_chain matEq_trans [
    matMul_congr_left (matMul U V m m d) d m d hl,
    matMul_assoc S e (matMul U V m m d) d m m d,
    matMul_congr_right S d m d ?_]
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_assoc e U V m m m d),
    matMul_congr_left V m m d (flip ue),
    matMul_assoc U e V m m m d,
    matMul_congr_right U m m d ev]

theorem restrict_section_intertwine
    (sv : Γ ⊢[PRAAx] matEq (matMul S V d m d) (identityMat d) d d)
    (uv : Γ ⊢[PRAAx] matEq (matMul U V m m d) (matMul V M m d d) m d) :
    Γ ⊢[PRAAx] matEq (restrict V S U m d) M d d := by
  unfold restrict
  exact ipra_chain matEq_trans [
    matMul_congr_right S d m d uv,
    matEq_symm (matMul_assoc S V M d m d d),
    matMul_congr_left M d d d sv,
    matMul_id_left M d d]

theorem powerLift_of_section_compression
    (sys : Γ ⊢[PRAAx] cutSystem G A T R e c m)
    (mark : Γ ⊢[PRAAx] cutMark A T R X m)
    (lv : Γ ⊢[PRAAx] matEq (matMul L V d m d) (identityMat d) d d)
    (vl : Γ ⊢[PRAAx] matEq (matMul V L m d m) e m m)
    (hl : Γ ⊢[PRAAx] matEq L (matMul S e d m m) d m)
    (act : Γ ⊢[PRAAx] matEq (restrict V S A m d) (powerTest H B d i) d d)
    (sel : Γ ⊢[PRAAx] matEq (restrict V S X m d) P d d) :
    Γ ⊢[PRAAx] powerLift A (matMul e X m m m) m H B P V L d i := by
  ipra_obtain ⟨_,_,_,ta,sa,hc,_,ts⟩ := sys
  ipra_obtain ⟨_,_,xt,xs⟩ := mark
  have nz := positive_nonzero hc
  have ae := flip (commute_of_shift nz (commute_mul (flip ta) (flip sa)) ts)
  have xe := flip (commute_of_shift nz (commute_mul xt xs) ts)
  have ev := mean_fixes_inclusion lv vl
  exact powerLift_of_compression sys mark lv vl
    (matEq_trans (restrict_mean_eq_section hl ev ae) act)
    (matEq_trans (restrict_mean_eq_section hl ev xe) sel)

theorem meanRestriction_of_section
    (lv : Γ ⊢[PRAAx] matEq (matMul L V d m d) (identityMat d) d d)
    (vl : Γ ⊢[PRAAx] matEq (matMul V L m d m) e m m)
    (hl : Γ ⊢[PRAAx] matEq L (matMul S e d m m) d m)
    (ke : Γ ⊢[PRAAx] commutes K e m)
    (xe : Γ ⊢[PRAAx] commutes X e m)
    (act : Γ ⊢[PRAAx] matEq (restrict V S K m d) B d d)
    (sel : Γ ⊢[PRAAx] matEq (restrict V S X m d) P d d) :
    Γ ⊢[PRAAx] meanRestriction K e X m B P V L d := by
  have ev := mean_fixes_inclusion lv vl
  exact ipra_and [lv, vl,
    matEq_trans (restrict_mean_eq_section hl ev ke) act,
    matEq_trans (restrict_mean_eq_section hl ev xe) sel]

theorem meanRestriction_of_generator_section
    (cut : Γ ⊢[PRAAx] generatorCut G K T R e c δ m)
    (mark : Γ ⊢[PRAAx] generatorMark G K T X m)
    (lv : Γ ⊢[PRAAx] matEq (matMul L V d m d) (identityMat d) d d)
    (vl : Γ ⊢[PRAAx] matEq (matMul V L m d m) e m m)
    (hl : Γ ⊢[PRAAx] matEq L (matMul S e d m m) d m)
    (act : Γ ⊢[PRAAx] matEq (restrict V S K m d) B d d)
    (sel : Γ ⊢[PRAAx] matEq (restrict V S X m d) P d d) :
    Γ ⊢[PRAAx] meanRestriction K e X m B P V L d := by
  have gm := generatorCut_mean cut mark
  exact meanRestriction_of_section lv vl hl gm.andE₁ gm.andE₂.andE₁ act sel

#print axioms mean_fixes_inclusion
#print axioms restrict_mean_eq_section
#print axioms restrict_section_intertwine
#print axioms powerLift_of_section_compression
#print axioms meanRestriction_of_section
#print axioms meanRestriction_of_generator_section

end LeanProofs.IPRA.Analysis.RationalEqualizerTrace
