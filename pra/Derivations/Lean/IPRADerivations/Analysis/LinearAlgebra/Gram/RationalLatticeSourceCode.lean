import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeStabilizerCode

/-! # Run the source catalogue on a pair of matrices in the frame context -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

variable {Y Z a b c d G H U V J T h : PTm n}

open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalIntegralBlocks (subst_integerRect)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
variable {A B : PTm n}

open RationalSplitColumn (extend extend_integer extend_compose extend_product subst_extend
  respects respects_identity)

open RationalSplitColumn (CosetTable)
variable {K L : PTm n}

open RationalSplitColumn.CosetTable (canonical parameters subst_parameters accepts subst_accepts
  listed subst_listed)

def typeProgram : PTm 2 :=
  let M := fstT (var 1)
  let q := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  sourceBit (fstT (fstT w)) (sndT (fstT w)) (fstT (var 0)) (sndT (var 0)) M q
    (sndT (sndT (sndT w)))

theorem typeProgram_at (G J Z H T M q t h : PTm n) :
    Γ ⊢[PRAAx] inst2 typeProgram (pairT H T) (frameContext G J Z M q t h) ≐
      sourceBit G J H T M q h := by
  simp only [typeProgram,frameContext,parameters,inst2,subst_sourceBit,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let w := pairT (pairT G J) (pairT Z (pairT t h))
  have tail := snd_pair (Γ := Γ) M (pairT q w)
  have data := tail.sndE
  have gj := data.fstE
  have rest := data.sndE
  have th := rest.sndE
  ipra_congr (sourceBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [gj.fstE,gj.sndE,fst_pair H T,snd_pair H T,fst_pair M (pairT q w),tail.fstE,th.sndE]
    using [subst_sourceBit]

theorem listed_iff (G J Z H T M q t h : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (listed typeProgram H T (frameContext G J Z M q t h))
      (matchesType G J H T M q h) := by
  unfold listed
  ipra_rw [typeProgram_at G J Z H T M q t h]
  exact sourceBit_iff _ _ _ _ _ _ _

#print axioms listed_iff

end LeanProofs.IPRA.Analysis.RationalLatticeBox
