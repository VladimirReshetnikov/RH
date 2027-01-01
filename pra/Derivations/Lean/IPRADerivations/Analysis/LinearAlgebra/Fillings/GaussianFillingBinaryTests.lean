import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBinarySelectors

/-! # Locating the active tests

The slot indexed by (p,a,b) is p*W + (L + (B*a+b)).
Conversely every selector in the family either uses the original
leading rows or occurs at one of these slots. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBinary

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.GeneratedModels (theory decode_rectangle of_derivation mem_or_iff)
open LeanProofs.IPRA.Foundations.IntervalBranch (of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.StackedRowBlockIndexing (block_row_index_lt block_row_div_mod)
open GaussianInitialSelectors (initialRows)
open TerminalFillingProductAction (height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b p A B L W f : PTm n}

def index (L W B p a b : PTm n) := p*W+(L+(B*a+b))

ipra_subst index

theorem pair_lt (ha : Γ ⊢[PRAAx] lt a A) (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] lt (B*a+b) (A*B) :=
  lt_congr (.eqRefl _) (mul_comm _ _) (block_row_index_lt _ _ _ _ ha hb)

theorem position_lt (room : Γ ⊢[PRAAx] le (L+A*B) W)
    (ha : Γ ⊢[PRAAx] lt a A) (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] lt (L+(B*a+b)) W :=
  lt_of_lt_of_le (by ipra_le sl (pair_lt ha hb)) room

theorem index_lt (room : Γ ⊢[PRAAx] le (L+A*B) W) (hp : Γ ⊢[PRAAx] lt p f)
    (ha : Γ ⊢[PRAAx] lt a A) (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] lt (index L W B p a b) (f*W) :=
  Order.mul_add_lt_mul hp (position_lt room ha hb)

theorem group_index (p : PTm n) (room : Γ ⊢[PRAAx] le (L+A*B) W)
    (ha : Γ ⊢[PRAAx] lt a A) (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] quo (index L W B p a b) W ≐ p ⋏ rem (index L W B p a b) W ≐ L+(B*a+b) := by
  have hc := position_lt room ha hb
  exact BlockSum.qr_block (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hc)) hc

theorem selector_test (w h D : PTm n) (room : Γ ⊢[PRAAx] le (L+A*B) W)
    (hp : Γ ⊢[PRAAx] lt p f) (ha : Γ ⊢[PRAAx] lt a A) (hb : Γ ⊢[PRAAx] lt b B) :
    Γ ⊢[PRAAx] entry (selectors w A B h L W D (f*W)) (index L W B p a b) ≐ test w A B h p a b := by
  refine (selectors_at _ _ _ _ _ _ _ (index_lt room hp ha hb)).eqTrans ?_
  have e := group_index p room ha hb
  ipra_rw [e.andE₁,e.andE₂] using [subst_slot]
  unfold slot
  refine (of_le _ _ (le_add_right _ _)).eqTrans ?_
  ipra_rw [add_monus' (B*a+b) L] using [Foundations.IntervalBranch.subst_below,subst_active]
  refine (of_lt _ _ (pair_lt ha hb)).eqTrans ?_
  have d := block_row_div_mod B a b (le_trans (Common.one_le_succ _) hb) hb
  unfold active
  ipra_rw [d.andE₁,d.andE₂] using [subst_test]

theorem classify {M : PRAModel} {z : M.V} {i f W : PTm 1}
    (w A B h L D : PTm 1) (hi : lt i (f*W) ∈ theory M z) :
    (entry (selectors w A B h L W D (f*W)) i ≐ initialRows (height (entry D i))) ∈ theory M z ∨
    ∃ p a b, lt p f ∈ theory M z ∧ lt a A ∈ theory M z ∧ lt b B ∈ theory M z ∧
      (i ≐ index L W B p a b) ∈ theory M z := by
  let c := rem i W
  let t := monus c L
  have e := ipra_fact [hi] => selectors_at w A B h L W D hi
  rcases mem_or_iff.mp (of_derivation (M := M) (x := z) .nil (lt_or_le c L)) with left | lo
  · exact .inl (ipra_fact [e,left] => e.eqTrans (of_lt _ _ left))
  rcases mem_or_iff.mp (of_derivation (M := M) (x := z) .nil (lt_or_le t (A*B))) with mid | right
  · obtain ⟨a,b,ha,hb,pair⟩ := decode_rectangle mid
      (ipra_fact [mid] => OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) mid))
    have hp := ipra_fact [hi] => (Foundations.QuotientCoordinates.bounds f W i hi).andE₁
    refine .inr ⟨quo i W,a,b,hp,ha,hb,?_⟩
    ipra_derive [hi,lo,pair]
    have hw := OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hi)
    exact (div_mod_at (x := i) (Common.pos_of_one_le hw)).andE₁.eqTrans
      (congrAdd (mul_comm _ _) ((eq_add_of_le lo).eqTrans
        (congrAdd (.eqRefl L) (pair.eqTrans (congrAdd (mul_comm _ _) (.eqRefl b))))))
  · exact .inl (ipra_fact [e,lo,right] => e.eqTrans ((of_le _ _ lo).eqTrans (of_le _ _ right)))

#print axioms subst_index
#print axioms pair_lt
#print axioms position_lt
#print axioms index_lt
#print axioms group_index
#print axioms selector_test
#print axioms classify

end LeanProofs.IPRA.Analysis.GaussianFillingBinary
