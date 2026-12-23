import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotientNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexComputedTwists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantInactiveTwist
import IPRADerivations.Foundations.MaximalContexts.Instances

/-! # Nonvanishing of the computed local ratios

The two global corrections share one coefficient list. Its norm
occurs in the volume slot even when the auxiliary exponent is zero.
The local data only have to supply three nonzero norms. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm.Stacks

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory all_iff mem_imp_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open RationalMonicAction (outer_nonzero)
open RationalMonicDivisibility (product_list_nonzero relative_quotient)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalPrimeValuationOrder (nonzero_divide)
open RationalScalarRows (residue_shape)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (ready shaped)
open TerminalIndexStack (twisted residue)
open private ratio_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantInactiveTwist

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorTests (a : Data n) (d A B X Y : PTm n) :=
  nonzero (norm a.F (twisted a A B d).D a.degree) ⋏
  nonzero (norm a.F (residue a.modulus a.degree X d) a.degree) ⋏
  nonzero (norm a.F (residue a.modulus a.degree Y d) a.degree)

theorem computed_ratios (a : Data n) (r d A B X Y : PTm n)
    (equal : a.gamma = a.volume) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hn : Γ ⊢[PRAAx] nonzero (a.q r)) (tests : Γ ⊢[PRAAx] factorTests a d A B X Y) :
    let z := computed a d A B X Y
    Γ ⊢[PRAAx] nonzero (ratio a a.gamma z.gamma) ⋏ nonzero (ratio a a.volume z.volume) := by
  intro z
  unfold factorTests at tests
  ipra_rcases tests as ⟨gram,left,right⟩
  have len : Γ ⊢[PRAAx] Foundations.SequenceComposition.length a.F ≐ a.degree :=
    sequence_length _ _ _
  have hd := (ready a.modulus a.degree a.pairing a.columnCount (a.entryDegree+a.entryDegree) hm).andE₂.andE₂
  have outer := outer_nonzero a.F a.D a.G a.Z a.degree (a.auxiliary r) hm len
    (shaped _ _) hd (shaped _ _) (shaped _ _) hn
  have g : Γ ⊢[PRAAx] nonzero (norm a.F z.G a.degree) :=
    product_list_nonzero hm len (shaped _ _) (residue_shape _ _ _ _ hm)
      (residue_shape _ _ _ _ hm) left right
  have v : Γ ⊢[PRAAx] nonzero (norm a.F z.Z a.degree) :=
    (relative_quotient (A := (twisted a A B d).D) (B := a.D) hm len (shaped _ _)
      (ready _ _ _ _ _ hm).andE₂.andE₂ hd gram outer.andE₁).andE₁
  rw [equal]
  exact .andI (nonzero_divide outer.andE₂ g) (nonzero_divide outer.andE₂ v)

variable (s : Stacks) (a : Data 1)

def factorTestsAt (p : PTm 1) :=
  factorTests a (TerminalThetaPolynomial.degree (pred a.degree))
    (inst2 s.left p (var 0)) (inst2 s.right p (var 0))
    (inst2 s.leftAux p (var 0)) (inst2 s.rightAux p (var 0))

theorem ratios_at {Δ : List (Fm PTm 1)} (p r : PTm 1)
    (equal : a.gamma = a.volume) (hm : Δ ⊢[PRAAx] le one a.degree)
    (hn : Δ ⊢[PRAAx] nonzero (a.q r)) (tests : Δ ⊢[PRAAx] s.factorTestsAt a p) :
    Δ ⊢[PRAAx] nonzero (inst2 (gammaRatio a (s.build a).gamma) p (var 0)) ⋏
      nonzero (inst2 (volumeRatio a (s.build a).volume) p (var 0)) := by
  have h := computed_ratios a r (TerminalThetaPolynomial.degree (pred a.degree))
    (inst2 s.left p (var 0)) (inst2 s.right p (var 0))
    (inst2 s.leftAux p (var 0)) (inst2 s.rightAux p (var 0)) equal hm hn tests
  rw [← s.twist_at a p] at h
  have eg : inst2 (gammaRatio a (s.build a).gamma) p (var 0) =
      ratio a a.gamma (inst2 (s.build a).gamma p (var 0)) :=
    ratio_at a a.gamma p _
  have ev : inst2 (volumeRatio a (s.build a).volume) p (var 0) =
      ratio a a.volume (inst2 (s.build a).volume p (var 0)) :=
    ratio_at a a.volume p _
  rw [eg,ev]
  exact h

theorem live_of_factors {M : PRAModel} {x : M.V} (r N : PTm 1)
    (gen : Generated M x) (equal : a.gamma = a.volume)
    (hm : le one a.degree ∈ theory M x) (hn : nonzero (a.q r) ∈ theory M x)
    (tests : ∀ p : PTm 1, lt p N ∈ theory M x → prime p ∈ theory M x →
      s.factorTestsAt a p ∈ theory M x) :
    (s.build a).live a N ∈ theory M x := by
  rw [Twists.live,all_iff gen]
  intro p
  simp only [Fm.subst_imp,Fm.subst_and,subst_lt,Fermat.subst_prime,subst_nonzero,
    Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,mem_imp_iff]
  intro hi hp
  have h := tests p hi hp
  have sub : Syn.inst p = ![p,var 0] := by funext i; fin_cases i <;> rfl
  rw [sub]
  exact ipra_fact [hm,hn,h] => s.ratios_at a p r equal hm hn h

#print axioms computed_ratios
#print axioms ratios_at
#print axioms live_of_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm.Stacks
