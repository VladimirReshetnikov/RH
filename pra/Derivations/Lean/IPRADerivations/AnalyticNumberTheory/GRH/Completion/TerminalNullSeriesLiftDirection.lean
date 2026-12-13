import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftPair

/-! The pure direction pair in the substituted coupling has the
lifted pairing as coefficient. Read the source price at that pair. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private priceBody from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialPrice
open TerminalNullChoice (neighborCharge subst_neighborCharge)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem height_point_pure (N h i q : PTm n)
    (hh : Γ ⊢[PRAAx] lt h N) (hi : Γ ⊢[PRAAx] lt i (succ h)) :
    Γ ⊢[PRAAx] pureAt (heightDegrees (heightPoint N h i q) N) N q h :=
  pure_of_full _ _ _ _ hh ((height_point_degree_at _ _ _ _ _ hi hh).eqTrans
    ((congrMul (eqb_of_eq (.eqRefl _)) (.eqRefl _)).eqTrans (one_mul _)))
    (height_point_degree _ _ _ _ hh hi)

theorem height_point_contraction (p F S H e X Y N h i j m l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] lt h N)
    (hi : Γ ⊢[PRAAx] lt i (succ h)) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] entry (outerCoefficient p F S H (heightPoint N h i (pw p e)) X Y N j m) l ≐
      entry (liftPairing p F S H e (entry X (succ h)) Y i j m) l := by
  let A := heightPoint N h i (pw p e)
  have d := height_point_degree N h i (pw p e) hh hi
  have a := height_point_pure N h i (pw p e) hh hi
  have u := pure_multinomial_one _ _ _ _ a d
  refine (entry_congr (outer_coefficient_pure p F S H e A X Y N h j m hp d a u) (.eqRefl l)).eqTrans ?_
  unfold A
  ipra_rw [height_point_here N h i (pw p e) hh] using [subst_entry,subst_couplingCoefficient]
  exact point_contraction _ _ _ _ _ _ _ _ _ _ _ _ hp hi hl

theorem sum_point (f : PTm 2) (x N i q : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ eqb (Syn.shift i) (var 0) * Syn.shift q)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ q := by
  refine Prf.eqTrans ?_ (point_degree N i q hi)
  apply sum_congr_bounded f degreeBody
  ipra_enter [hj] using [subst_pointPowers]
  rw [degree_body_at]
  have eq := h.allOpen.wk.impE hj
  exact eq.eqTrans (point_powers_at _ _ _ _ hj).eqSymm

theorem point_price_at (N i q Z u j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 priceBody j (pairT (pointPowers N i q) (pairT Z u)) ≐
      eqb i j * (q*(entry Z i+u)) := by
  refine Prf.eqTrans (t := entry (pointPowers N i q) j * (entry Z j + u)) ?_ ?_
  · ipra_eval [priceBody,subst_entry]
  refine (congrMul (point_powers_at _ _ _ _ hj) (.eqRefl _)).eqTrans ((mul_assoc _ _ _).eqTrans ?_)
  ipra_cases (eq_or_ne i j) as [eq,ne]
  · ipra_rw [eq] using [subst_entry]
  ipra_rw [eqb_of_ne ne,zero_mul,zero_mul]

theorem point_price (N i q Z u : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] monomialPrice (pointPowers N i q) N Z u ≐ q*(entry Z i+u) := by
  apply sum_point _ _ _ _ _ hi
  ipra_enter [hj] using [subst_pairT,subst_pointPowers,subst_entry]
  exact point_price_at _ _ _ _ _ _ hj

theorem zero_price (N i Z u : PTm n) :
    Γ ⊢[PRAAx] monomialPrice (pointPowers N i zero) N Z u ≐ zero := by
  apply sum_zero_of_bounded
  ipra_enter [hj] using [subst_pairT,subst_pointPowers]
  exact (point_price_at _ _ _ _ _ _ hj).eqTrans
    ((congrMul (.eqRefl _) (zero_mul _)).eqTrans (mul_zero _))

#print axioms height_point_pure
#print axioms height_point_contraction
#print axioms sum_point
#print axioms point_price_at
#print axioms point_price
#print axioms zero_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
