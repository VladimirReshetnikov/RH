import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PowerWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedSolver

/-! Passing from X to p^(a−b) X multiplies the j-th power column
by p^((a−b)j). The uncharged table uses the same fixed dummy prime
two at every place. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedValuation

export LeanProofs.IPRA.Analysis.RationalPrimeIntegralSum (integral_of_nonnegative)
export LeanProofs.IPRA.Analysis.RationalPowerWeights (pays subst_pays scaled)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedValuation

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open Primes (prime)
open RationalGaussianEmbedding (embed embed_congr embed_multiply)
open RationalIntegerNormalization (normalize)
open RationalPrimeValuation (ratio)
open TerminalIndexedAction (power)
open TerminalIndexedColumn (get)
open TerminalIndexedMatrix (lift)
open TerminalIndexedOrbit (basis vector column at_row)
open TerminalIndexedRatio (clock)
open TerminalIndexedRelation (term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.RationalPowerWeights (weight subst_weight)

def neutral (F G m S j : PTm n) := term two F G m S zero zero zero j
def source (F G m S : PTm n) := lift (basis two F G m S zero zero zero) m
def charged (p F G m S a b : PTm n) := lift (basis p F G m S a b zero) m

ipra_subst neutral
ipra_subst source
ipra_subst charged

theorem unit (p j : PTm n) : Γ ⊢[PRAAx] clock two zero zero zero j ≐ ratio p zero zero := by
  have ez : Γ ⊢[PRAAx] j*zero+zero*zero+zero ≐ zero := by ipra_ring
  have eq := ((congrAp2 powF ez (.eqRefl two)).eqTrans (pw_zero two)).eqTrans (pw_zero p).eqSymm
  ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with [eq,eq] using [clock,ratio]

theorem scale (p a b j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qmul (embed (clock two zero zero zero j)) (embed (weight p a b j)) ≐
      embed (clock p a b zero j) := by
  refine (qmul_congr (embed_congr (unit p j)) (.eqRefl _)).eqTrans
    ((embed_multiply _ _).eqSymm.eqTrans
      (embed_congr ((TerminalIndexedRatio.add _ _ _ _ _ hp).eqTrans ?_)))
  unfold clock
  ipra_congr (ratio (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,
    show Γ ⊢[PRAAx] zero+j*a ≐ j*a+zero*b+zero by ipra_ring,
    show Γ ⊢[PRAAx] zero+j*b ≐ j*b+zero*a+zero by ipra_ring]

theorem split (p a b m j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] qmul (embed (weight p a b j)) (embed (weight p a b (monus m j))) ≐
      embed (weight p a b m) := by
  refine (embed_multiply _ _).eqSymm.eqTrans
    (embed_congr ((TerminalIndexedRatio.add _ _ _ _ _ hp).eqTrans ?_))
  have e := eq_add_of_le hj
  ipra_congr (ratio (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,
    (add_mul j (monus m j) a).eqSymm.eqTrans (congrMul e.eqSymm (.eqRefl a)),
    (add_mul j (monus m j) b).eqSymm.eqTrans (congrMul e.eqSymm (.eqRefl b))] using [weight]

theorem at_power (p F G m S a b i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (term p F G m S a b zero j) i zero ≐
      qmul (embed (weight p a b j)) (cell (neutral F G m S j) i zero) := by
  have hm := le_trans (Common.one_le_succ i) hi
  have eq := TerminalIndexedPowers.scaled F G m _ _ _ (j*S) hm len hf (scale p a b j hp)
  exact (TerminalIndexedMatrix.get eq hi hm).eqSymm.eqTrans
    (TerminalIndexedScale.right _ _ _ _ _ hi hm)

theorem at_column (p F G m S a b i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (charged p F G m S a b) i j ≐
      qmul (embed (weight p a b j)) (cell (source F G m S) i j) :=
  (get (column p F G m S a b zero j hj) hi).eqTrans
    ((at_power _ _ _ _ _ _ _ _ _ hp len hf hi).eqTrans
      (qmul_congr (.eqRefl _) (get (column two F G m S zero zero zero j hj) hi).eqSymm))

#print axioms at_power
#print axioms at_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedCharge
