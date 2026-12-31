import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianStackedBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDirectBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSide

/-! # The auxiliary Gram bound from the common packet and filling bounds

A filled row uses N coordinates and the auxiliary response skips
the translation sum. The bound holds at every embedding, with no
hypothesis on the selected columns beyond the common source test. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDirectBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianColumnEnergy (blockRadius stacked)
open GaussianMatrixEnergy (columnRadius subst_columnRadius)
open RationalArgmin (rationalLE transitive)
open RationalSignedInteger (natCode)
open TerminalGeneratorFilling (filling subst_filling)
open TerminalGeneratorReference (sources subst_sources referenceClasses subst_referenceClasses)
open TerminalGeneratorSide (reference subst_reference)
open TerminalRowGramMixedHadamard (auxiliaryColumns)
open TerminalRowGramDiagonal (diagonalValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {A P m D H i c b N k G X r j F K L : PTm n}

def energy (b c N G H K : PTm n) :=
  let B := N*(K*(G*(H*H)))
  (b*c)*(B*B)

ipra_subst energy

theorem diagonal (src : Γ ⊢[PRAAx] sources A P m D H c N k G X r)
    (hf : Γ ⊢[PRAAx] filling F b N K) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) (ha : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue one (reference F P m i c b N k G X r) (b*c) zero j)
      (natCode (energy b c N G H K)) := by
  refine stacked (A := G*(H*H)) (X := referenceClasses P m i c N k G X r) hf hb hj ?_
  unfold blockRadius columnRadius
  ipra_enter [hh,hy] with [src,hi,hj,ha] using
    [subst_sources,subst_entry,subst_referenceClasses,subst_columnRadius]
  exact entry_bound src hi hh hy hj ha

theorem auxiliary (src : Γ ⊢[PRAAx] sources A P m D H c N k G X r)
    (hf : Γ ⊢[PRAAx] filling F b N K) (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] lt i m) (cap : Γ ⊢[PRAAx] rationalLE (natCode (energy b c N G H K)) L) :
    Γ ⊢[PRAAx] auxiliaryColumns one (reference F P m i c b N k G X r) (b*c) k r zero L := by
  unfold auxiliaryColumns
  ipra_enter [hj,ha] with [src,hf,hb,hi,cap] using [subst_sources,subst_filling,subst_reference,
    subst_energy,RationalSignedInteger.subst_natCode]
  exact transitive (diagonal src hf hb hi hj ha) cap

#print axioms diagonal
#print axioms auxiliary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDirectBound
