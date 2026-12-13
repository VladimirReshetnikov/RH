import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesPathExpansion

/-! Prime-power lower bounds for individual coefficient choices add
under products, without a nonvanishing hypothesis for other words. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_multiply subst_value)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open TerminalJetExponential (scalar)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
local notation "ν" => RationalPrimeValuation.value
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (multiply subst_multiply select subst_select select_zero select_one)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open Totatives (sg_lt sg_le)
open TerminalFillingKronecker (totalDegree)
open RationalPrimeValuation (value_of_representation)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open Valuation (val)
open ValuationMul (val_one val_congr)
open LeanProofs.ConciseIPRA
variable {n : ℕ} {Γ : List (Fm PTm n)}

def atomCost (p y c : PTm n) :=
  nonzero y ⟶ zle (ZT.ofNat c) (ν p y)
ipra_subst atomCost [subst_nonzero,subst_value]

theorem atom_cost_one (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] atomCost p scalarOne zero := by
  have h : Γ ⊢[PRAAx] nonzero scalarOne ⋏
      ZT.eq (ν p scalarOne) (⟨val p (zabs (ZT.ofNat one)),val p one⟩ : ZT n) := by
    exact value_of_representation p _ _ _ hp
      (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one)) (le_refl _)
      (RationalIntegerNormalization.normalize_preserves_value _ _ (le_refl one))
  have e : Γ ⊢[PRAAx] ZT.eq (⟨val p (zabs (ZT.ofNat one)),val p one⟩ : ZT n) (ZT.ofNat zero) :=
    (congrAdd ((val_congr p (zabs_ofNat one)).eqTrans (val_one hp.andE₁)) (.eqRefl zero)).eqTrans
      (congrAdd (.eqRefl _) (val_one hp.andE₁).eqSymm)
  refine .impI (zle_congr rfl ?_ (zle_refl (ZT.ofNat zero)))
  rw [ZT.toZ_eq h.andE₂.wk,ZT.toZ_eq e.wk]

theorem atom_cost_product (p x y c d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] atomCost p x c) (hy : Γ ⊢[PRAAx] atomCost p y d) :
    Γ ⊢[PRAAx] atomCost p (multiply x y) (c+d) := by
  refine .impI ?_
  have f := TerminalIndexedFactors.factors x y (Prf.hyp0 (Γ := Γ) (φ := nonzero (multiply x y)))
  have e := (value_multiply p x y hp.wk f.andE₁ f.andE₂).andE₂
  refine zle_congr ?_ ?_ (zle_add (hx.wk.impE f.andE₁) (hy.wk.impE f.andE₂))
  · simp [ZT.toZ_add,ZT.toZ_ofNat]
  · rw [ZT.toZ_eq e]

#print axioms atom_cost_one
#print axioms atom_cost_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
