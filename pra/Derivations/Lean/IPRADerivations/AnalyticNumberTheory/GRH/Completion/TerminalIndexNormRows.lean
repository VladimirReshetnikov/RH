import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormPlaces

/-! # Derive the two local rows from the sample itself

Put each norm valuation in a single entry. Its column sum has the
right sign and size at every prime. Full rank of the corrected
sample supplies nonvanishing, leaving just the uncorrected Gram. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalMonicScalarNorm (norm subst_norm)
open RationalValuationColumn (charges total)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalGainPrice (at_shift)
open TerminalIndexEffective (request allPrimes)
open TerminalLatticeSample (PlaceProof)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r : PTm 1) (a : Data 1)

def auxiliaryNorm := norm a.F a.G a.degree
def volumeNorm := norm a.F a.Z a.degree

theorem correction_of_norms (p x : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] correction P (charges (auxiliaryNorm a) P) (charges (volumeNorm a) P) a p x := by
  have g := total (auxiliaryNorm a) P a.degree p x hm
  have z := total (volumeNorm a) P a.degree p x hm
  have read (b : PTm 1) :
      scalarAt (norm a.F (TerminalCrossScalar.rows b a.degree) a.degree) x =
        norm (atInput a x).F (TerminalCrossScalar.rows (scalarAt b x) (scalarAt a.degree x))
          (scalarAt a.degree x) := by
    simp only [scalarAt,subst_norm,Data.F,atInput,TerminalCrossScalar.subst_rows]
  unfold auxiliaryNorm Data.G at g
  unfold volumeNorm Data.Z at z
  rw [read] at g z
  have bound {b c : ZT n} (e : Γ ⊢[PRAAx] ZT.eq b c) : Γ ⊢[PRAAx] zle c b := by
    ipra_zle 0 with ZT.toZ_eq e
  exact .andI (bound g) (bound z)

def normInput (B : PTm 2) :=
  input s P τ h (charges (auxiliaryNorm a) P) (charges (volumeNorm a) P) a B

def gramTests (N : PTm 1) :=
  let p : PTm 2 := var 0
  let x : PTm 2 := var 1
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    gram p (scalarAt r x) (request s one τ h p x) (s.rounded.val p x) (atInput a x))

theorem places_of_gram {Δ : List (Fm PTm 1)} (B : PTm 2) (hm : Δ ⊢[PRAAx] le one a.degree)
    (cap : Δ ⊢[PRAAx] allPrimes s P τ h h) :
    let b := normInput s P τ h a B
    (Δ ⊢[PRAAx] gramTests s τ h r a ((b.chart r).extent s)) → PlaceProof Δ s b r := by
  intro b t
  apply places s P τ h r _ _ a B hm cap
  unfold checks
  ipra_enter [hi,hp] with [hm]
  exact .andI ((t.allOpen.wk.wk.impE hi).impE hp)
    (correction_of_norms P a (var 0) (var 1) (by rw [at_shift]; exact hm))

#print axioms correction_of_norms
#print axioms places_of_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
