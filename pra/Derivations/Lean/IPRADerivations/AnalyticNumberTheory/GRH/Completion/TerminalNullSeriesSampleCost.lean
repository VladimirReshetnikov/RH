import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleCharge

/-! Accumulate a single prime factor per selected slot, counting the
pairing and the residual charge together. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_multiply value_of_representation subst_value)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
open Valuation (val)
open ValuationMul (val_one val_congr)
local notation "ν" => RationalPrimeValuation.value
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (totalDegree)
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open RationalIntegerNormalization (normalize subst_normalize)
open TerminalJetExponential (scalar scalar_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def chargedSlot (p V D I g z c : PTm n) :=
  le g (V*I + V*D*c) ⋏ le one (pw p c*z) ⋏ val p (pw p c*z) ≐ one
ipra_subst chargedSlot [FactorVector.subst_val]

def chargedPrefix (p V D I G Z C i : PTm n) :=
  let c := totalDegree C i
  let y := pw p c * gradeInput Z i
  le (totalDegree G i) (seriesBudget V D I i c) ⋏ le one y ⋏ val p y ≐ i
ipra_subst chargedPrefix [totalDegree,FactorVector.subst_val]

theorem charged_next (p V D I G Z C i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ih : Γ ⊢[PRAAx] chargedPrefix p V D I G Z C i)
    (slot : Γ ⊢[PRAAx] chargedSlot p V D I (entry G i) (entry Z i) (entry C i)) :
    Γ ⊢[PRAAx] chargedPrefix p V D I G Z C (succ i) := by
  refine .andI (le_congr (series_degree_succ _ _).eqSymm (series_budget_next _ _ _ _ _).eqSymm
    (add_le_add₂ ih.andE₁ slot.andE₁)) ?_
  have e : Γ ⊢[PRAAx] pw p (totalDegree C (succ i)) * gradeInput Z (succ i) ≐
      pw p (totalDegree C i) * gradeInput Z i * (pw p (entry C i) * entry Z i) := by
    ipra_rw [series_degree_succ,input_next,pw_add]
    ipra_ring
  ipra_rw [e] using [FactorVector.subst_val]
  refine .andI (Common.one_le_mul _ _ ih.andE₂.andE₁ slot.andE₂.andE₁) ?_
  exact (ValuationMul.val_mul hp (Common.pos_of_one_le ih.andE₂.andE₁)
    (Common.pos_of_one_le slot.andE₂.andE₁)).eqTrans
      ((congrAdd ih.andE₂.andE₂ slot.andE₂.andE₂).eqTrans (by ipra_ring))

def chargedSpots (p V D I G Z C i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶ chargedSlot (Syn.shift p) (Syn.shift V)
    (Syn.shift D) (Syn.shift I) (entry (Syn.shift G) (var 0)) (entry (Syn.shift Z) (var 0))
    (entry (Syn.shift C) (var 0)))
ipra_subst chargedSpots [Syn.subst_shift,Syn.shift_subst]

theorem charged_prefix (p V D I G Z C i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] chargedSpots p V D I G Z C i) :
    Γ ⊢[PRAAx] chargedPrefix p V D I G Z C i := by
  ipra_induct_upto i using [subst_chargedPrefix]
  · refine .andI (le_congr (sum_zero _ _).eqSymm (.eqRefl _) (zero_le _)) ?_
    unfold totalDegree gradeInput
    ipra_rw [sum_zero,pw_zero,prod_zero,one_mul] using [FactorVector.subst_val]
    exact .andI (le_refl _) (val_one hp.andE₁)
  · ipra_step [ih,hj] with [hp,h] using [subst_chargedPrefix,subst_chargedSpots,Fermat.subst_prime]
    refine charged_next _ _ _ _ _ _ _ _ hp ih ?_
    ipra_elim h at (var 0) with [hj] using [chargedSpots,subst_chargedSlot,subst_entry]

#print axioms charged_next
#print axioms charged_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
