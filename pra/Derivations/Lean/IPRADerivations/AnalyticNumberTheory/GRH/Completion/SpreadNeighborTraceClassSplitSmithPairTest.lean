import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithPairWords

/-! The word test checks the two coefficients of one CM pullback
and the two local integrality bits. The parameters include the two
transition matrices, so the test works for independent split ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (clearMap divideMap transport subst_transport subst_clearMap subst_divideMap)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart (halfRank residual)
open SpreadCodedTraceFamily (codedRealify matZero okPull0 okPull1 subst_codedRealify
  subst_matZero subst_okPull0 subst_okPull1)
open SpreadCodedPAdicIntegrality (matDivisibleBit subst_matDivisibleBit
  matDivisible_of_bit bit_of_matDivisible)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l w a b c d : PTm n}

def pairChecks (p q W C U V w : PTm n) :=
  let N := two*W
  let A := readA (p*q) W w
  let B := readB (p*q) W w
  let Z := matZero W W
  let X := transport U (divideMap (codedRealify A B W) (p*q) N) V N
  pairT (pairT (sameBit (okPull0 C Z A B W) (clearMap C (p*q*(p*q)) W) W W)
    (sameBit (okPull1 C Z A B W) Z W W))
    (pairT (matDivisibleBit p zero X N N) (matDivisibleBit q zero X N N))

ipra_subst pairChecks [subst_sameBit,subst_matDivisibleBit,subst_okPull0,subst_okPull1,
  subst_matZero,subst_clearMap,subst_readA,subst_readB,subst_transport,subst_divideMap,
  subst_codedRealify]

def pairTest : PTm 2 :=
  let pq := fstT (fstT (var 1))
  let wc := sndT (fstT (var 1))
  let uv := sndT (var 1)
  pairChecks (fstT pq) (sndT pq) (fstT wc) (sndT wc) (fstT uv) (sndT uv) (var 0)

def accepted : PTm 2 := pairT (pairT one one) (pairT one one)

def arguments (s e p k q l : PTm n) :=
  pairT (pairT (pairT p q) (pairT (halfRank s e) (residual s e)))
    (pairT (inbound s e p k) (outbound s e q l))

theorem pair_test (p q W C U V w : PTm n) :
    Γ ⊢[PRAAx] inst2 pairTest w (pairT (pairT (pairT p q) (pairT W C)) (pairT U V)) ≐
      pairChecks p q W C U V w := by
  ipra_eval [pairTest,subst_pairChecks]

private theorem parts (h : Γ ⊢[PRAAx] pairT a b ≐ pairT c d) :
    Γ ⊢[PRAAx] a ≐ c ⋏ b ≐ d :=
  .andI ((fst_pair _ _).eqSymm.eqTrans ((congrFst h).eqTrans (fst_pair _ _)))
    ((snd_pair _ _).eqSymm.eqTrans ((congrSnd h).eqTrans (snd_pair _ _)))

theorem accepted_at (w x : PTm n) :
    Γ ⊢[PRAAx] inst2 accepted w x ≐ pairT (pairT one one) (pairT one one) := by
  ipra_eval [accepted]

theorem passes_of_test (s e p k q l w : PTm n)
    (h : Γ ⊢[PRAAx] inst2 pairTest w (arguments s e p k q l) ≐
      inst2 accepted w (arguments s e p k q l)) :
    Γ ⊢[PRAAx] passes s e p k q l w := by
  have u := parts ((pair_test _ _ _ _ _ _ _).eqSymm.eqTrans
    (h.eqTrans (accepted_at _ _)))
  have f := parts u.andE₁
  have g := parts u.andE₂
  exact .andI (grid_integer _ _ _) (.andI (grid_integer _ _ _)
    (.andI (.andI (same_of_sameBit f.andE₁) (same_of_sameBit f.andE₂))
      (.andI (matDivisible_of_bit g.andE₁) (matDivisible_of_bit g.andE₂))))

theorem test_of_passes (s e p k q l w : PTm n)
    (h : Γ ⊢[PRAAx] passes s e p k q l w) :
    Γ ⊢[PRAAx] inst2 pairTest w (arguments s e p k q l) ≐
      inst2 accepted w (arguments s e p k q l) := by
  have u := h.andE₂.andE₂
  have f := u.andE₁
  have g := u.andE₂
  refine (pair_test _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (accepted_at _ _).eqSymm)
  exact congrPairT (congrPairT (sameBit_of_same f.andE₁) (sameBit_of_same f.andE₂))
    (congrPairT (bit_of_matDivisible g.andE₁) (bit_of_matDivisible g.andE₂))

#print axioms pair_test
#print axioms accepted_at
#print axioms passes_of_test
#print axioms test_of_passes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
