import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairTolerance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairDictionary

/-! The second program needs only the first sample key and two
extra scalars. These determine the precision for the address
search irrespective of the rank and the greedy labels. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiberVandermonde (table_lookup)
open SpreadColumnBasis (ambient ambient_at)
open SpreadGreedySequence (history subst_history)
open SpreadTranslateTuple (labels subst_labels)
open SpreadTranslateStack (stack width subst_stack subst_width)
open SpreadTranslatedTable (translate subst_translate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalCrossStack (subst_adjust)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def companionInput (key aux : PTm n) :=
  let W := fstT (fstT key)
  let m := fstT (sndT (fstT key))
  let i := sndT (sndT (fstT key))
  let G := fstT (sndT (sndT key))
  let X := sndT (sndT (sndT key))
  companions W m i one (pairedPrecision (fstT aux) G X (sndT aux))

ipra_subst companionInput [subst_companions,subst_pairedPrecision]

def companionReader (θ τ : PTm 1) :=
  companionInput θ τ

def secondProgram (P : PTm 3) (θ τ : PTm 1) :=
  mirrorProgram P θ (companionReader θ τ)

variable (θ τ : PTm 1) (W m i N G X y B R : PTm n)

theorem read_companions (reader : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i N G X)
    (aux : Γ ⊢[PRAAx] inst1 τ y ≐ pairT B R) :
    Γ ⊢[PRAAx] inst1 (companionReader θ τ) y ≐ companions W m i one (pairedPrecision B G X R) := by
  change Γ ⊢[PRAAx] Syn.subst ![y] (companionInput θ τ) ≐ _
  rw [subst_companionInput]
  change Γ ⊢[PRAAx] companionInput (inst1 θ y) (inst1 τ y) ≐ _
  ipra_rw [reader,aux] using [subst_companionInput,subst_inst1,subst_companions,subst_pairedPrecision]
  ipra_eval [companionInput,sampleKey,subst_companions,subst_pairedPrecision]

theorem companion_translates (P : PTm 3) (a c d : PTm n)
    (reader : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i N G X)
    (aux : Γ ⊢[PRAAx] inst1 τ y ≐ pairT B R)
    (p : Γ ⊢[PRAAx] pairedPool W (companions W m i one (pairedPrecision B G X R)) m i one B
      (pairedPrecision B G X R)) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] translateFits (packetProgram P θ) (packetProgram (secondProgram P θ τ) θ)
      a (N*c) d y one R :=
  unit_translates P θ (companionReader θ τ) W _ m i N G X y a c d B R reader
    (read_companions _ _ _ _ _ _ _ _ _ _ _ reader aux) p hR

#print axioms read_companions
#print axioms companion_translates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
