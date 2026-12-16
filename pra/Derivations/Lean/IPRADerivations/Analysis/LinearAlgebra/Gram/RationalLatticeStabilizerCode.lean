import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeSourceBit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetDecoder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetSources

/-! # Run the stabilizer test on a packed residue key -/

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

def frameContext (G J Z M q t h : PTm n) :=
  parameters M q (pairT (pairT G J) (pairT Z (pairT t h)))

ipra_subst frameContext [subst_parameters]

def memberProgram : PTm 2 :=
  let M := fstT (var 1)
  let q := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  let G := fstT (fstT w)
  let J := sndT (fstT w)
  let Z := fstT (sndT w)
  let t := fstT (sndT (sndT w))
  let h := sndT (sndT (sndT w))
  stabilizerBit G J Z (readRect M q q (var 0)) M q t h

theorem memberProgram_at (G J Z k M q t h : PTm n) :
    Γ ⊢[PRAAx] inst2 memberProgram k (frameContext G J Z M q t h) ≐
      stabilizerBit G J Z (readRect M q q k) M q t h := by
  simp only [memberProgram,frameContext,parameters,inst2,subst_stabilizerBit,subst_readRect,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let w := pairT (pairT G J) (pairT Z (pairT t h))
  have tail := snd_pair (Γ := Γ) M (pairT q w)
  have data := tail.sndE
  have gj := data.fstE
  have rest := data.sndE
  have th := rest.sndE
  ipra_congr (stabilizerBit (var 0) (var 1) (var 2)
    (readRect (var 3) (var 4) (var 4) (var 5)) (var 3) (var 4) (var 6) (var 7) : PTm 8)
    with [gj.fstE,gj.sndE,rest.fstE,fst_pair M (pairT q w),tail.fstE,.eqRefl k,th.fstE,th.sndE]
    using [subst_stabilizerBit,subst_readRect]

def frameTable : CosetTable := canonical memberProgram

theorem accepts_iff (hm : Γ ⊢[PRAAx] le one M) (w : Γ ⊢[PRAAx] integralFrame G J Z q t h)
    (x : Γ ⊢[PRAAx] integerMatrix X q) :
    Γ ⊢[PRAAx] Fm.iff (frameTable.accepts X M q (frameContext G J Z M q t h))
      (stabilizes G J Z X M q t h) := by
  change Γ ⊢[PRAAx] Fm.iff (neg (inst2 memberProgram (rectKey X q q M)
    (frameContext G J Z M q t h) ≐ zero)) _
  ipra_rw [memberProgram_at G J Z _ M q t h]
  exact (stabilizerBit_iff _ _ _ _ _ _ _ _).iffTrans (stabilizes_read hm w x)

#print axioms accepts_iff

end LeanProofs.IPRA.Analysis.RationalLatticeBox
