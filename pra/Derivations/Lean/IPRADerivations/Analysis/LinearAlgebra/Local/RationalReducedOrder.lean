import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGramReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualReduction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorOrder

/-! # Reduced residue algebras away from the dual scale -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMetricGraph (boundedOrder subst_boundedOrder)
open RationalStarAlgebraTraceForm (regRep subst_regRep basisTraceGram_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a C h X r N x : PTm n}

def squareTest (p E h x : PTm n) :=
  let A := regRep E h x
  integralRect p A h h ⟶ bound p (matMul A A h h h) h h (ZT.ofNat one) ⟶
    bound p A h h (ZT.ofNat one)

ipra_subst squareTest [subst_integralRect,subst_regRep,subst_bound,subst_matMul]

def reducedAt (p E h : PTm n) :=
  Fm.all (squareTest (Syn.shift p) (Syn.shift E) (Syn.shift h) (var 0))

ipra_subst reducedAt [subst_squareTest,RationalMatrixAlgebra.subst_up_shift]

theorem reduced_apply (red : Γ ⊢[PRAAx] reducedAt p E h)
    (i : Γ ⊢[PRAAx] integralRect p (regRep E h x) h h)
    (z : Γ ⊢[PRAAx] bound p (matMul (regRep E h x) (regRep E h x) h h h) h h (ZT.ofNat one)) :
    Γ ⊢[PRAAx] bound p (regRep E h x) h h (ZT.ofNat one) := by
  have t : Γ ⊢[PRAAx] squareTest p E h x := by
    ipra_elim red at x using [reducedAt,subst_squareTest]
  exact (t.impE i).impE z

theorem reduced_of_dual (hp : Γ ⊢[PRAAx] prime p)
    (o : Γ ⊢[PRAAx] boundedOrder E a C h X r N)
    (ix : Γ ⊢[PRAAx] integerRect X r h) (good : Γ ⊢[PRAAx] neg (dvd p N)) :
    Γ ⊢[PRAAx] reducedAt p E h := by
  unfold reducedAt squareTest
  ipra_enter [i,z] with [hp,o,ix,good] using [subst_prime,subst_boundedOrder,subst_integerRect,
    subst_integralRect,subst_regRep,subst_bound,subst_matMul]
  unfold boundedOrder at o
  ipra_rcases o as ⟨_,star,basis,ic,_,w⟩
  exact recover_gram hp (basisTraceGram_symmetric _ _ _ _ star) w ix good
    (gram_radical hp star basis ic i z)

#print axioms reduced_apply
#print axioms reduced_of_dual

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
