import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLettersDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWordList
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRouteRows

/-! List the monomials of a routed coupling in source address order.
Each address contributes once, even when two packed exponents coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (volume subst_volume subst_degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gammaWordBody : PTm 2 :=
  let v := fstT (var 1)
  let w := sndT (var 1)
  pairT (letterIndex (fstT v) (var 0) (routedIndex (sndT v) (fstT w) (var 0)) (sndT w)) zero

def gammaWords (d Q b m T k : PTm n) :=
  make gammaWordBody (volume Q b m) (pairT (pairT d (b*m)) (pairT T k))
ipra_subst gammaWords [subst_make,subst_volume]

theorem gamma_words_count (d Q b m T k : PTm n) :
    Γ ⊢[PRAAx] count (gammaWords d Q b m T k) ≐ volume Q b m :=
  count_make _ _ _

theorem gamma_words_exponent (d Q b m T k u : PTm n) (hu : Γ ⊢[PRAAx] lt u (volume Q b m)) :
    Γ ⊢[PRAAx] exponent (gammaWords d Q b m T k) u ≐ letterIndex d u (routedIndex (b*m) T u) k := by
  have e : Γ ⊢[PRAAx] inst2 gammaWordBody u (pairT (pairT d (b*m)) (pairT T k)) ≐
      pairT (letterIndex d u (routedIndex (b*m) T u) k) zero := by
    ipra_eval [gammaWordBody,subst_letterIndex,subst_routedIndex]
  exact (congrFst ((term_make gammaWordBody _ _ _ hu).eqTrans e)).eqTrans (fst_pair _ _)

theorem gamma_partner_lt (Q b m T B u : PTm n) (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (hu : Γ ⊢[PRAAx] lt u (volume Q b m)) :
    Γ ⊢[PRAAx] lt (routedIndex (b*m) T u) (volume Q b m) := by
  have e := mul_assoc (Γ := Γ) Q b m
  exact lt_congr (.eqRefl _) e.eqSymm (routed_index_lt _ _ _ _ _ perm (lt_congr (.eqRefl _) e hu))

theorem gamma_words_homogeneous (d Q b m T k B : PTm n)
    (perm : Γ ⊢[PRAAx] siteMap T B Q) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] homogeneous d (volume Q b m) (gammaWords d Q b m T k) (k+one) := by
  refine homogeneous_of _ _ _ _ ?_
  ipra_enter [hu] with [perm,hk] using [subst_siteMap,subst_gammaWords,subst_volume,subst_count]
  ipra_scope u sh Δ shifting [d,Q,b,m,T,k,B]
  have hit := lt_congr (.eqRefl _) (gamma_words_count d' Q' b' m' T' k') hu
  have partner := gamma_partner_lt Q' b' m' T' B' u perm hit
  ipra_rw [gamma_words_exponent _ _ _ _ _ _ _ hit,(succ_eq_add_one k').eqSymm] using [subst_degreeWord]
  exact letter_degree _ _ _ _ _ hit partner hk

#print axioms subst_gammaWords
#print axioms gamma_words_count
#print axioms gamma_words_exponent
#print axioms gamma_partner_lt
#print axioms gamma_words_homogeneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
