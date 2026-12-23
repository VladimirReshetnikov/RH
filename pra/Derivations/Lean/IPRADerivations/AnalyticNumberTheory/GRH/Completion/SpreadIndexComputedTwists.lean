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

/-- Compute both factors before choosing how to supply the stack entries. -/
def computed {n : ℕ} (a : Data n) (d A B X Y : PTm n) :=
  let g := productList a.F (residue a.modulus a.degree X d)
    (residue a.modulus a.degree Y d) a.degree
  let v := quotientList a.F (twisted a A B d).D a.D a.degree
  twist a g v

theorem computed_identities {n : ℕ} {Δ : List (Fm PTm n)} (a : Data n)
    (k d A B X Y : PTm n) (hm : Δ ⊢[PRAAx] le one a.degree) :
    let z := computed a d A B X Y
    (Δ ⊢[PRAAx] nonzero (z.q k)) → (Δ ⊢[PRAAx] comparisons z d A B X Y) := by
  intro z hn
  have deg : Δ ⊢[PRAAx] le one z.degree := hm
  have len : Δ ⊢[PRAAx] Foundations.SequenceComposition.length z.F ≐ z.degree :=
    sequence_length _ _ _
  exact .andI (quotient_list_of_product z.F z.D z.G z.Z z.degree (z.auxiliary k)
    (twisted z A B d).D deg len (shaped _ _)
    (ready _ _ _ _ _ deg).andE₂.andE₂ (ready _ _ _ _ _ deg).andE₂.andE₂
    (shaped _ _) (shaped _ _) hn)
    (product_list z.F (residue z.modulus z.degree X d)
      (residue z.modulus z.degree Y d) z.degree deg len (shaped _ _))

variable (b : Stacks) (a : Data 1)

def degree := Syn.shift (TerminalThetaPolynomial.degree (pred a.degree))

def build : Twists :=
  let z := computed (atInput a (var 1 : PTm 2)) (degree a) b.left b.right b.leftAux b.rightAux
  ⟨z.gamma,z.volume,degree a,b.left,b.right,b.leftAux,b.rightAux⟩

theorem identities {Δ : List (Fm PTm 2)} (k : PTm 2)
    (hm : Δ ⊢[PRAAx] le one (Syn.shift a.degree)) :
    let z := (b.build a).model a
    (Δ ⊢[PRAAx] nonzero (z.q k)) →
    (Δ ⊢[PRAAx] comparisons z (degree a) b.left b.right b.leftAux b.rightAux) := by
  refine computed_identities (atInput a (var 1 : PTm 2)) k (degree a)
    b.left b.right b.leftAux b.rightAux ?_
  change Δ ⊢[PRAAx] le one (SignedGammaWindowSelection.Grid.scalarAt a.degree (var 1 : PTm 2))
  rw [at_shift]
  exact hm

theorem twist_at (p : PTm 1) :
    twist a (inst2 (b.build a).gamma p (var 0)) (inst2 (b.build a).volume p (var 0)) =
      computed a (TerminalThetaPolynomial.degree (pred a.degree))
        (inst2 b.left p (var 0)) (inst2 b.right p (var 0))
        (inst2 b.leftAux p (var 0)) (inst2 b.rightAux p (var 0)) := by
  simp only [build,computed,twist,inst2,degree,atInput,at_shift,subst_shift_unary,
    Data.F,Data.D,Data.pairing,twisted,TerminalIndexSplit.changed,
    RationalMonicAction.subst_productList,RationalMonicAction.subst_quotientList,
    TerminalIndexStack.subst_residue,TerminalIndexStack.subst_pad,
    TerminalCrossScalar.subst_rows,TerminalLocalPair.subst_scalar,TerminalCrossGram.subst_gram,
    PTm.subst_add]

/-- Read the computed comparisons at a supplied index, outside the universal tests. -/
theorem identities_at {Γ : List (Fm PTm 1)} (p r : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.degree) :
    let z := twist a (inst2 (b.build a).gamma p (var 0)) (inst2 (b.build a).volume p (var 0))
    (Γ ⊢[PRAAx] nonzero (z.q r)) →
    (Γ ⊢[PRAAx] comparisons z (TerminalThetaPolynomial.degree (pred a.degree))
      (inst2 b.left p (var 0)) (inst2 b.right p (var 0))
      (inst2 b.leftAux p (var 0)) (inst2 b.rightAux p (var 0))) := by
  rw [twist_at]
  exact computed_identities a r _ _ _ _ _ hm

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

#print axioms computed_identities
#print axioms identities
#print axioms twist_at
#print axioms identities_at
#print axioms tested

end Stacks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
