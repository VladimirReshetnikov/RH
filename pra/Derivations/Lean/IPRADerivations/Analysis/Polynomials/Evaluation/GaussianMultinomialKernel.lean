import IPRADerivations.Core.Chain
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianMultinomialExpansion
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugationFiniteOperations
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # The multinomial kernel on a pair of Gaussian vectors

Conjugation and coordinatewise products pass through each Kronecker
monomial. The power of the inner product can consequently be evaluated
using a single diagonal of multinomial weights. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.Analysis.GaussianMultinomial

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
  (monomial variablePower paired_product digitBody digit_at)
open LeanProofs.IPRA.Combinatorics.Multinomial (kernelWeight)
open GaussianRationalConjugation (point subst_point point_congr point_power)
open GaussianRationalConjugationFiniteOperations (point_body_at point_product)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (power_product qmul_commutative)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open RationalSignedInteger (natCode)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i N : PTm n}

def pairsBody : PTm 2 :=
  qmul (point (entry (fstT (var 1)) (var 0))) (entry (sndT (var 1)) (var 0))

def pairs (X Y N : PTm n) := sequence pairsBody N (pairT X Y)
ipra_subst pairs

theorem pairs_at (X Y : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (pairs X Y N) i ≐ qmul (point (entry X i)) (entry Y i) := by
  ipra_seq hi [pairsBody,subst_qmul,subst_point,subst_entry]

theorem monomial_pairs (X Y b N e : PTm n) :
    Γ ⊢[PRAAx] monomial (pairs X Y N) b N e ≐
      qmul (point (monomial X b N e)) (monomial Y b N e) := by
  unfold monomial
  refine Prf.eqTrans ?_ (qmul_congr (point_product digitBody N (pairT X (pairT b e))).eqSymm (.eqRefl _))
  apply paired_product
  ipra_enter [hi] using [subst_pairs,subst_pairT]
  rw [point_body_at]
  refine (digit_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    (qmul_congr (point_congr (digit_at _ _ _ _)) (digit_at _ _ _ _)).eqSymm)
  unfold variablePower
  ipra_rw [pairs_at _ _ hi] using [subst_power]
  exact (power_product _ _ _).eqTrans (qmul_congr (point_power _ _).eqSymm (.eqRefl _))

theorem term_pairs (X Y T N e t : PTm n) :
    Γ ⊢[PRAAx] term (pairs X Y N) T N e t ≐
      qmul (point (monomial X (succ T) N e))
        (qmul (embed (natCode (kernelWeight T N e t))) (monomial Y (succ T) N e)) := by
  exact ipra_chain [qmul_congr (.eqRefl _) (monomial_pairs _ _ _ _ _),
    ← qmul_associative _ _ _,qmul_congr (qmul_commutative _ _) (.eqRefl _),qmul_associative _ _ _]

#print axioms subst_pairs
#print axioms pairs_at
#print axioms monomial_pairs
#print axioms term_pairs

end LeanProofs.IPRA.Analysis.GaussianMultinomial
