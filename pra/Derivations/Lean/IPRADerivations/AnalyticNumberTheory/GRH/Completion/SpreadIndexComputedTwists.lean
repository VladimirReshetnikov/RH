import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotientProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistColumns

/-! # Recover the local twist from the two stacks

Multiply the auxiliary residues to get gamma. Divide the twisted
Gram determinant by the original one to get the volume factor.
The local gain proof supplies the required nonvanishing. The
stack degree comes directly from the theta polynomial width. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicAction (productList quotientList product_list quotient_list_of_product)
open RationalPrimeValuation (nonzero)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (ready shaped)
open TerminalGainPrice (at_shift)
open TerminalIndexSplit (scalar)
open TerminalIndexStack (twisted residue comparisons graphTests)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedPair (atInput)

structure Stacks where
  left : PTm 2
  right : PTm 2
  leftAux : PTm 2
  rightAux : PTm 2

namespace Stacks

variable (b : Stacks) (a : Data 1)

def degree := Syn.shift (TerminalThetaPolynomial.degree (pred a.degree))

def build : Twists :=
  let z := atInput a (var 1 : PTm 2)
  let X := residue z.modulus z.degree b.leftAux (degree a)
  let Y := residue z.modulus z.degree b.rightAux (degree a)
  let g := productList z.F X Y z.degree
  let v := quotientList z.F (twisted z b.left b.right (degree a)).D z.D z.degree
  ⟨g,v,(degree a),b.left,b.right,b.leftAux,b.rightAux⟩

theorem identities {Δ : List (Fm PTm 2)} (k : PTm 2)
    (hm : Δ ⊢[PRAAx] le one (Syn.shift a.degree)) :
    let z := (b.build a).model a
    (Δ ⊢[PRAAx] nonzero (z.q k)) →
    (Δ ⊢[PRAAx] comparisons z (degree a) b.left b.right b.leftAux b.rightAux) := by
  intro z hn
  have deg : Δ ⊢[PRAAx] le one z.degree := by
    rw [show z.degree = Syn.shift a.degree from at_shift _]
    exact hm
  have len : Δ ⊢[PRAAx] Foundations.SequenceComposition.length z.F ≐ z.degree :=
    sequence_length _ _ _
  exact .andI (quotient_list_of_product z.F z.D z.G z.Z z.degree (z.auxiliary k)
    (twisted z b.left b.right (degree a)).D deg len (shaped _ _)
    (ready _ _ _ _ _ deg).andE₂.andE₂ (ready _ _ _ _ _ deg).andE₂.andE₂
    (shaped _ _) (shaped _ _) hn)
    (product_list z.F (residue z.modulus z.degree b.leftAux (degree a))
      (residue z.modulus z.degree b.rightAux (degree a)) z.degree deg len (shaped _ _))

variable {Γ : List (Fm PTm 1)} (s : SourceData) (r W L N : PTm 1)

def tests :=
  let p : PTm 2 := var 0
  let x : PTm 2 := var 1
  let z := atInput a x
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    graphTests z p (scalar p (-s.rounded.val p x)) (Syn.shift W) (Syn.shift L)
      (Syn.shift r) (degree a) b.left b.right b.leftAux b.rightAux)

theorem tested (width : a.entryDegree = TerminalThetaRows.width (pred a.degree))
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (cols : Γ ⊢[PRAAx] b.tests a s r W L N) :
    Γ ⊢[PRAAx] (b.build a).tests s r a W L N := by
  unfold Twists.tests
  ipra_enter [hi,hp] with [hm]
  have h := (cols.allOpen.wk.wk.impE hi).impE hp
  refine .andI ?_ (.andI (.impI (b.identities a (Syn.shift r) hm.wk Prf.hyp0)) h)
  change _ ⊢[PRAAx] (atInput a (var 1 : PTm 2)).entryDegree ≐ degree a + degree a
  rw [show (atInput a (var 1 : PTm 2)).entryDegree = Syn.shift a.entryDegree from at_shift _,width]
  simp only [TerminalThetaRows.width,degree,Syn.shift,PTm.subst_add]
  exact .eqRefl _

#print axioms identities
#print axioms tested

end Stacks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
