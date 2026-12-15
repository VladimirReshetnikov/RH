import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalDividedPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainMargins

/-! Exponent tables, read in row-major order from a single radix word.
For every table the divided power weight is the product of
Mᵢⱼ^eᵢⱼ / eᵢⱼ! over the cells of the rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column subst_row subst_column)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalScalarDeterminantGaussianEmbedding (product subst_product product_zero product_succ)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalGaussianEmbedding (scalarOne)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (u v w : PTm n) := pairT u (pairT v w)
ipra_subst data

def table : PTm 3 := digit (fstT (sndT (var 2))) (sndT (sndT (var 2)))
  (var 0*fstT (var 2)+var 1)

theorem table_at (b v w i j : PTm n) :
    Γ ⊢[PRAAx] inst3 table i j (data b v w) ≐ digit v w (i*b+j) := by
  simp only [table,data,inst3,subst_digit,subst_fstT,subst_sndT,PTm.subst_add,PTm.subst_mul,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ipra_rw [snd_pair b (pairT v w),fst_pair b (pairT v w),fst_pair v w,snd_pair v w]
    using [subst_digit]

export RationalDividedPowers
  (dividedPower subst_dividedPower shuffle one_squared joined iterated distributed divided_scale)

def factor (M v w k : PTm n) := dividedPower (entry M k) (digit v w k)
ipra_subst factor

private def factorRaw : PTm 4 := factor (var 1) (var 2) (var 3) (var 0)
def factorBody : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 2 (var 1))) factorRaw

theorem factor_at (M v w k : PTm n) :
    Γ ⊢[PRAAx] inst2 factorBody k (data M v w) ≐ factor M v w k := by
  refine (subst_pairVector_eq (k := 2) factorRaw k ![M,v,w]).eqTrans ?_
  unfold factorRaw
  rw [subst_factor]
  simp only [Syn.subst_var]
  exact .eqRefl _

def weight (M v w k : PTm n) := product factorBody k (data M v w)
ipra_subst weight

theorem weight_zero (M v w : PTm n) :
    Γ ⊢[PRAAx] weight M v w zero ≐ scalarOne := product_zero _ _

theorem weight_succ (M v w k : PTm n) :
    Γ ⊢[PRAAx] weight M v w (succ k) ≐
      multiply (weight M v w k) (dividedPower (entry M k) (digit v w k)) :=
  (product_succ _ _ _).eqTrans (multiply_congr (.eqRefl _) (factor_at _ _ _ _))

def accepts (A B a b v w : PTm n) := margins table A B a b (data b v w)
ipra_subst accepts

#print axioms table_at
#print axioms factor_at
#print axioms weight_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetChain
