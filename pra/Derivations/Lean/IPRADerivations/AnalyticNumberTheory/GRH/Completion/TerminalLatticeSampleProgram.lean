import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleAddressLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisInduced

/-! Build the untranslated coordinate program from packet addresses.
The full request records a pool, an embedding and the dimensions.
Each translate uses exactly the same data as the final sample. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianTranslatedNonconstant (recode_congr subst_recode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open SpreadColumnBasis (ambient ambient_at)
open SpreadTranslateTuple (labels)
open SpreadTranslateStack (stack width subst_stack subst_width)
open TerminalGeneratorCoordinate (projected subst_projected)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleKey (W d i k G X : PTm n) := pairT (pairT W (pairT d i)) (pairT k (pairT G X))

ipra_subst sampleKey

def packetValue (P : PTm 3) (a t j b : PTm n) :=
  let k := fstT (sndT a)
  projected (selected (fstT (fstT a)) (inst3 P (quo t k) j b) k
    (fstT (sndT (sndT a))) (sndT (sndT (sndT a)))) (fstT (sndT (fstT a)))
    (sndT (sndT (fstT a))) (rem t k) (fstT (sndT (sndT a))) (sndT (sndT (sndT a)))

ipra_subst packetValue [subst_inst3,subst_selected,subst_projected]

def packetProgram (P : PTm 3) (θ : PTm 1) : PTm 3 :=
  packetValue P (inst1 θ (sndT (var 2))) (var 0) (var 1) (var 2)

variable (P : PTm 3) (θ : PTm 1) (W d i k G X y : PTm n)

theorem program_at (t j g : PTm n) (a : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W d i k G X) :
    Γ ⊢[PRAAx] inst3 (packetProgram P θ) t j (pairT g y) ≐
      projected (selected W (inst3 P (quo t k) j (pairT g y)) k G X) d i (rem t k) G X := by
  ipra_eval [inst3,packetProgram,subst_packetValue,subst_inst1]
  ipra_rw [a] using [subst_packetValue,subst_inst1]
  have hk : Γ ⊢[PRAAx] fstT (sndT (sampleKey W d i k G X)) ≐ k := by ipra_eval [sampleKey]
  ipra_eval [packetValue,sampleKey]
  change Γ ⊢[PRAAx] projected (selected W
    (inst3 P (quo t (fstT (sndT (sampleKey W d i k G X)))) j (pairT g y)) k G X) d i (rem t k) G X ≐ _
  ipra_rw [hk] using [subst_projected,subst_selected,subst_inst3]

#print axioms program_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
