import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeMonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCommon

/-! # The monic tests with the original sample field

In the absence of a further local extension, the given field and
one coefficient witness for each correction already supply the
modulus and both norm identifications.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalIntegralBuffers (coefficients subst_coefficients)
open RationalMonicBasisTest (relative_one subst_relative)
open RationalMonicDomain (domain subst_domain)
open RationalMonicFamilyProduct (nonzero_norm)
open RationalMonicScalarNorm (norm subst_norm)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarRows (rows shaped subst_rows)
open TerminalCorrectedGram (Data)
open TerminalIndexNorm (auxiliaryNorm volumeNorm)
open TerminalLatticeSample (fixed fieldInput polynomial witness coefficient_detects)
open TerminalWeightedPair (atInput)

variable {Γ : List (Fm PTm 1)}

namespace LocalField

def same (a : Data 1) : LocalField :=
  ⟨one,Syn.shift a.modulus,Syn.shift a.gamma,Syn.shift a.volume⟩

theorem same_reads (a : Data 1)
    (field : Γ ⊢[PRAAx] domain a.F a.degree)
    (ga : Γ ⊢[PRAAx] nonzero (auxiliaryNorm a))
    (vo : Γ ⊢[PRAAx] nonzero (volumeNorm a))
    (int : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      coefficients (var 0) (Syn.shift a.modulus) (Syn.shift a.degree))) :
    Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      (same a).reads a.degree (Syn.shift (auxiliaryNorm a)) (Syn.shift (volumeNorm a))) := by
  simp only [auxiliaryNorm,volumeNorm,Data.F,Data.G,Data.Z] at field ga vo ⊢
  ipra_enter [hp] with [field,ga,vo] using [subst_domain,subst_rows,subst_nonzero,subst_norm]
  dsimp only [reads,F,A,Z,size,same]
  refine .andI (le_refl _) (.andI ?_ (.andI ?_ (.andI ?_ ?_)))
  · ipra_rw [one_mul (Syn.shift a.degree)] using [subst_domain,subst_rows]
    exact field
  · ipra_rw [one_mul (Syn.shift a.degree)] using [subst_coefficients]
    exact int.allOpen.wk.impE hp
  · ipra_rw [one_mul (Syn.shift a.degree)] using [subst_relative,subst_rows,subst_norm]
    exact relative_one ga
  · ipra_rw [one_mul (Syn.shift a.degree)] using [subst_relative,subst_rows,subst_norm]
    exact relative_one vo

theorem sample_reads (a : TerminalTraceGram.Data 1) (L r j l : PTm 1)
    (field : Γ ⊢[PRAAx] fieldInput a L r)
    (g : Γ ⊢[PRAAx] witness (polynomial L a.gamma) a.degree j)
    (v : Γ ⊢[PRAAx] witness (polynomial L a.volume) a.degree l) :
    let f := fixed a L r
    Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      (same f).reads f.degree (Syn.shift (auxiliaryNorm f)) (Syn.shift (volumeNorm f))) := by
  let f := fixed a L r
  have hf : Γ ⊢[PRAAx] domain f.F f.degree := field.andE₂.andE₂.andE₁
  have modulus := SpreadRamifiedIndex.fixed_modulus a L r field
  simp only [atInput,TerminalWeightedWitness.read] at modulus
  refine same_reads f hf ?_ ?_ modulus
  · exact nonzero_norm f.F f.G f.degree field.andE₁ (sequence_length _ _ _) (shaped _ _)
      (shaped _ _) hf (coefficient_detects _ _ _ g)
  · exact nonzero_norm f.F f.Z f.degree field.andE₁ (sequence_length _ _ _) (shaped _ _)
      (shaped _ _) hf (coefficient_detects _ _ _ v)

#print axioms same_reads
#print axioms sample_reads

end LocalField

namespace MonicInputs

variable (d : MonicInputs) (f : Data 1) (q p m N : PTm 1) (R : ZB)

def fixedTests :=
  let b := LocalField.same f
  let P := (d.inputs b f).power N
  d.U.rawLevels d.X d.Y d.T d.T' R f.columnCount m (f.degree*P) N
    (d.volumeTest b f m) (d.pairs b f q p m N)

theorem fixed_tests (hm : Γ ⊢[PRAAx] le two m) (hd : Γ ⊢[PRAAx] le one f.degree)
    (reads : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      (LocalField.same f).reads f.degree (Syn.shift (auxiliaryNorm f)) (Syn.shift (volumeNorm f))))
    (h : Γ ⊢[PRAAx] d.fixedTests f q p m N R) :
    Γ ⊢[PRAAx] (d.inputs (LocalField.same f) f).tests f q p m N R := by
  apply d.to_tests (LocalField.same f) f _ _ q p m N R hm hd
  dsimp only [tests,SignedPrimeHeight.LiftComparison.rawLevels]
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hx,hy,same,weight,steps,images⟩
  exact .andI hx (.andI hy (.andI same (.andI (.andI (reads.allOpen.wk.wk.impE hp) weight)
    (.andI steps images))))

#print axioms fixed_tests

end MonicInputs
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
