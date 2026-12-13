import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkRegular
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkProduct

/-! Below the cutoff, the degree and the ordinary radix address are both
additive on regular indices. Thus evaluating their decoded monomials
commutes with each surviving Cauchy product term. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalFillingKronecker (totalDegree substitutedExponent merge_counts_total_degree
  merge_counts_exponent)
open MinorSubst (degreeWord degree_word_of_counts degree_word_bound)
open MonomialValue (monomial product_of_addresses)
open GaussianRationalHorner (qmul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divide_index {d U A x : PTm n} (eq : Γ ⊢[PRAAx] marked d U A ≐ x)
    (h : Γ ⊢[PRAAx] lt x (cutoff d U)) :
    Γ ⊢[PRAAx] level d U x ≐ totalDegree A U ⋏ payload d U x ≐ substitutedExponent A (succ d) U := by
  ipra_rw [eq.eqSymm] using [subst_level,subst_payload]
  exact marked_division _ _ _ (marked_degree_bound _ _ _ (lt_congr eq.eqSymm (.eqRefl _) h))

theorem regular_bounds (d U x : PTm n) (hx : Γ ⊢[PRAAx] regular d U x)
    (h : Γ ⊢[PRAAx] lt x (cutoff d U)) :
    Γ ⊢[PRAAx] le (level d U x) d ⋏ lt (payload d U x) (pw (succ d) U) ⋏
      degreeWord d U (payload d U x) (level d U x) := by
  have eq := hx.impE h
  have div := divide_index eq h
  have room := le_congr div.andE₁.eqSymm (.eqRefl _)
    (marked_degree_bound _ _ _ (lt_congr eq.eqSymm (.eqRefl _) h))
  have word := degree_word_of_counts _ _ _ _ _ div.andE₂.eqSymm div.andE₁.eqSymm room
  exact .andI room (.andI (degree_word_bound _ _ _ _ word room) word)

theorem regular_split (d U x y : PTm n) (hx : Γ ⊢[PRAAx] regular d U x)
    (hy : Γ ⊢[PRAAx] regular d U y) (h : Γ ⊢[PRAAx] lt (x+y) (cutoff d U)) :
    Γ ⊢[PRAAx] level d U (x+y) ≐ level d U x + level d U y ⋏
      payload d U (x+y) ≐ payload d U x + payload d U y := by
  have a := lt_of_le_of_lt (le_add_right _ _) h
  have b := lt_of_le_of_lt (le_add_left _ _) h
  have da := divide_index (hx.impE a) a
  have db := divide_index (hy.impE b) b
  have div := divide_index ((marked_merge _ _ _ _).eqTrans (congrAdd (hx.impE a) (hy.impE b))) h
  exact .andI (div.andE₁.eqTrans ((merge_counts_total_degree _ _ _).eqTrans
    (congrAdd da.andE₁ db.andE₁).eqSymm)) (div.andE₂.eqTrans ((merge_counts_exponent _ _ _ _).eqTrans
      (congrAdd da.andE₂ db.andE₂).eqSymm))

theorem regular_monomial (w d U x y : PTm n) (hx : Γ ⊢[PRAAx] regular d U x)
    (hy : Γ ⊢[PRAAx] regular d U y) (h : Γ ⊢[PRAAx] lt (x+y) (cutoff d U)) :
    Γ ⊢[PRAAx] monomial w (succ d) U (payload d U (x+y)) ≐
      qmul (monomial w (succ d) U (payload d U x)) (monomial w (succ d) U (payload d U y)) := by
  have a := regular_bounds d U x hx (lt_of_le_of_lt (le_add_right _ _) h)
  have b := regular_bounds d U y hy (lt_of_le_of_lt (le_add_left _ _) h)
  have c := regular_bounds _ _ _ (regular_add _ _ _ _ hx hy) h
  have split := regular_split _ _ _ _ hx hy h
  refine (MonomialValue.monomial_congr split.andE₂).eqTrans
    (product_of_addresses _ _ _ _ _ _ _ a.andE₂.andE₂.andE₁ b.andE₂.andE₂.andE₁ ?_)
  exact le_congr (split.andE₁.eqTrans (congrAdd a.andE₂.andE₂.andE₂ b.andE₂.andE₂.andE₂).eqSymm)
    (.eqRefl _) c.andE₁

#print axioms divide_index
#print axioms regular_bounds
#print axioms regular_split
#print axioms regular_monomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
