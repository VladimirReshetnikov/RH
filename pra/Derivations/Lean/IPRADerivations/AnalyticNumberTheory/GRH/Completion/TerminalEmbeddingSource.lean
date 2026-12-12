import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalEmbeddingMean

/-! Compute one correction row by summing the embedding charges at
that prime, with multiplicities. Only the original finite range and
the denominator of the unpowered rational matter for the local tests. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open RationalPrimeValuation (value)
open RationalSupMetric (numeratorOf denominatorOf subst_denominatorOf)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingMean (total packet local_bound)
open Valuation (val)
open ValuationMul (val_zero_of_not_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fees (E : ZB) (w : PTm 2) (m : PTm 1) : ZB :=
  let T := total E w (scalarAt m (var 1)) (pairT (var 0) (var 1))
  ⟨T.pos,T.neg⟩

def packets (a A E : ZB) (w : PTm 2) (m F : PTm 1) (q N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    packet A E w (Syn.shift q) (scalarAt F (Syn.shift x)) (scalarAt m (Syn.shift x))
      (var 0) (pairT (var 0) (Syn.shift x)) (a.val (var 0) (Syn.shift x)))

theorem fees_at (E : ZB) (w : PTm 2) (m : PTm 1) (p x : PTm n) :
    (fees E w m).val p x = total E w (scalarAt m x) (pairT p x) := by
  simp only [fees,total,ZB.sum,ZB.val,inst2,subst_ap2,subst_scalarAt,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem outside (p q : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (late : Γ ⊢[PRAAx] lt (denominatorOf q) p) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p q) := by
  let D := denominatorOf q
  have pos := Common.pos_of_one_le (RationalArgmin.denominator_positive (Γ := Γ) q)
  have no : Γ ⊢[PRAAx] neg (dvd p D) :=
    .impI (le_lt_absurd _ (dvd_le' (prime_eq_succ_pred hp.wk) Prf.hyp0 pos.wk) late.wk)
  have z := val_zero_of_not_dvd hp.andE₁ pos no
  exact le_congr ((zero_add _).eqTrans z).eqSymm (add_zero _).eqSymm (zero_le _)

theorem tests (a A E : ZB) (w : PTm 2) (m F : PTm 1) (q N C x : PTm n)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf q) N)
    (h : Γ ⊢[PRAAx] packets a A E w m F q N x) :
    Γ ⊢[PRAAx] TerminalCorrectedGain.tests a (fees E w m) (m*F)
      q (scalarAt (m*F) x) (scalarAt m x) N C x := by
  unfold TerminalCorrectedGain.tests
  ipra_enter [_hi,hp] with [cover] using [subst_scalarAt,subst_denominatorOf]
  ipra_scope p sh Δ shifting [q,N,x]
  ipra_split
  · refine .impI ?_
    have bound := local_bound A E w q' (scalarAt F x') (scalarAt m x') p (pairT p x')
      (a.val p x') ((h.allOpen.wk.wk.wk.impE Prf.hyp0).impE hp.wk)
    rw [fees_at]
    simp only [scalarAt,PTm.subst_mul] at bound ⊢
    exact bound
  · exact .impI (outside p q' hp.wk (le_trans cover.wk Prf.hyp0))

#print axioms outside
#print axioms tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalEmbeddingSource
