import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkTransformPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkTranspose

/-! Read the homogeneous part by summing one consecutive block in the
product of the transformed base polynomials. No extra degree test occurs
inside this sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMonicReconstruction (spike spike_hit spike_miss)
open RationalGaussianEmbedding (embed embed_zero)
open RationalGaussianRealPart (embed_congr)
open MinorSubst (digitTotal orderCoefficient)
open MonomialValue (monomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def blockData (W A N h d U : PTm n) := pairT (pairT W A) (pairT (pairT N h) (pairT d U))
ipra_subst blockData

def blockBody : PTm 2 :=
  let r := fstT (var 1)
  let s := fstT (sndT (var 1))
  let t := sndT (sndT (var 1))
  orderTerm (fstT r) (sndT r) (fstT s) (sndT s) (readIndex (fstT t) (sndT t) (var 0))

def block (W A N h d U J : PTm n) :=
  GaussianRationalFiniteSum.sum blockBody J (blockData W A N h d U)
ipra_subst block [GaussianRationalFiniteSum.subst_sum]

def evaluatedBlock (W A N h d U J w : PTm n) :=
  block (transform W N d U w) (transform A N d U w) N h d U J
ipra_subst evaluatedBlock

theorem block_at (W A N h d U i : PTm n) :
    Γ ⊢[PRAAx] inst2 blockBody i (blockData W A N h d U) ≐
      orderTerm W A N h (readIndex d U i) := by
  ipra_eval [blockBody,blockData,subst_orderTerm,subst_readIndex]

theorem rational_mask (W A N h d U i : PTm n)
    (hw : Γ ⊢[PRAAx] rationalSupport W N d U) (ha : Γ ⊢[PRAAx] rationalSupport A N d U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) :
    let a := embed (orderCoefficient W A N (readIndex d U i) h)
    Γ ⊢[PRAAx] spike d a (digitTotal (succ d) U i) ≐ a := by
  ipra_cases (eq_or_ne (digitTotal (succ d) U i) d) as [hit,miss] with [hw,ha,hi]
  · exact spike_hit _ _ _ hit
  · exact (spike_miss _ _ _ miss).eqTrans
      ((embed_congr (rational_order_zero _ _ _ _ _ _ _ hw ha hi miss)).eqTrans embed_zero).eqSymm

theorem block_term (W A N h d U w i : PTm n)
    (hw : Γ ⊢[PRAAx] rationalSupport W N d U) (ha : Γ ⊢[PRAAx] rationalSupport A N d U)
    (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U)) :
    let a := embed (orderCoefficient W A N (readIndex d U i) h)
    Γ ⊢[PRAAx] qmul (spike d a (digitTotal (succ d) U i)) (monomial w (succ d) U i) ≐
      orderTerm (transform W N d U w) (transform A N d U w) N h (readIndex d U i) := by
  refine (qmul_congr (rational_mask _ _ _ _ _ _ _ hw ha hi) (.eqRefl _)).eqTrans ?_
  refine (qmul_commutative _ _).eqTrans ?_
  refine (qmul_congr (MonomialValue.monomial_congr (address_division d U d i hi).andE₂.eqSymm)
    (.eqRefl _)).eqTrans ?_
  exact transform_order _ _ _ _ _ _ _ _ hw ha (read_below _ _ _ hi)

#print axioms block_at
#print axioms rational_mask
#print axioms block_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
