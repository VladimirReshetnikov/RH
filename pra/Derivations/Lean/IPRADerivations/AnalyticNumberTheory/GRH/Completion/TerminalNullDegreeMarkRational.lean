import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkAdditive

/-! The rational order series uses ascending raw indices. Check support
directly on those entries, including the two truncation guards in the
rational product. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPolynomialProductGaussianEmbedding (coefficient contribution contribution_inside
  contribution_outside contribution_body_at product product_lookup subst_product)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open GaussianRationalPolynomialProduct (subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rationalSupport (A N d U : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift N)) ⟶ neg (entry (Syn.shift A) (var 0) ≐ scalarZero) ⟶
    regular (Syn.shift d) (Syn.shift U) (var 0))
ipra_subst rationalSupport [Syn.shift_subst,Syn.subst_shift,subst_regular,subst_entry,subst_scalarZero]

theorem rational_at (A N d U x : PTm n) (h : Γ ⊢[PRAAx] rationalSupport A N d U)
    (hx : Γ ⊢[PRAAx] lt x (succ N)) (live : Γ ⊢[PRAAx] neg (entry A x ≐ scalarZero)) :
    Γ ⊢[PRAAx] regular d U x := by
  ipra_elim h at x with [hx,live] using [rationalSupport,subst_regular,subst_entry,subst_scalarZero]

theorem contribution_regular (P Q J K d U e i : PTm n)
    (ha : Γ ⊢[PRAAx] rationalSupport P J d U) (hb : Γ ⊢[PRAAx] rationalSupport Q K d U)
    (hi : Γ ⊢[PRAAx] lt i (succ J)) (live : Γ ⊢[PRAAx] neg (contribution P Q K e i ≐ scalarZero)) :
    Γ ⊢[PRAAx] regular d U e := by
  ipra_cases (lt_or_le e i) as [out,inside] with [ha,hb,hi,live]
  · exact .botE _ (live.impE (contribution_outside _ _ _ _ _ out))
  have eq := contribution_inside P Q K e i inside
  have a := rational_at _ _ _ _ _ ha hi (.impI (live.wk.impE (eq.wk.eqTrans
    ((multiply_congr Prf.hyp0 (.eqRefl _)).eqTrans (multiply_zero_left _)))))
  ipra_cases (lt_or_le (monus e i) (succ K)) as [ok,big] with [hb,live,inside,eq,a]
  · have b := rational_at _ _ _ _ _ hb ok (.impI (live.wk.impE (eq.wk.eqTrans
      ((multiply_congr (.eqRefl _) ((padded_inside _ _ _ ok.wk).eqTrans Prf.hyp0)).eqTrans
        (multiply_zero_right _)))))
    ipra_rw [eq_add_of_le inside] using [subst_regular]
    exact regular_add _ _ _ _ a b
  · exact .botE _ (live.impE (eq.eqTrans ((multiply_congr (.eqRefl _) (padded_outside _ _ _ big)).eqTrans
      (multiply_zero_right _))))

theorem rational_coefficient (P Q J K d U e : PTm n)
    (ha : Γ ⊢[PRAAx] rationalSupport P J d U) (hb : Γ ⊢[PRAAx] rationalSupport Q K d U)
    (live : Γ ⊢[PRAAx] neg (coefficient P Q K (succ J) e ≐ scalarZero)) :
    Γ ⊢[PRAAx] regular d U e := by
  ipra_cases (eq_or_ne (marked d U (digits d U e)) e) as [yes,no] with [ha,hb,live]
  · exact .impI yes.wk
  refine .impI (.botE _ (live.wk.impE (TerminalJetChain.sum_of_zero _ _ _ ?_)))
  have h : lt e (cutoff d U) :: neg (marked d U (digits d U e) ≐ e) :: Γ ⊢[PRAAx]
      lt e (cutoff d U) := Prf.hyp0
  have wa : lt e (cutoff d U) :: neg (marked d U (digits d U e) ≐ e) :: Γ ⊢[PRAAx]
      rationalSupport P J d U := ha.wk
  have wb : lt e (cutoff d U) :: neg (marked d U (digits d U e) ≐ e) :: Γ ⊢[PRAAx]
      rationalSupport Q K d U := hb.wk
  have fail : lt e (cutoff d U) :: neg (marked d U (digits d U e) ≐ e) :: Γ ⊢[PRAAx]
      neg (marked d U (digits d U e) ≐ e) := no.wk
  ipra_enter [hi] with [wa,wb,h,fail] using
    [subst_data,subst_rationalSupport,subst_marked,subst_digits,subst_cutoff,subst_scalarZero]
  refine (contribution_body_at _ _ _ _ _).eqTrans ?_
  ipra_scope i sh Δ shifting [P,Q,K,e]
  ipra_cases (eq_or_ne (contribution P' Q' K' e' i) scalarZero) as [z,nz] with [wa,wb,h,fail,hi]
  · exact z
  · exact .botE _ (fail.impE ((contribution_regular _ _ _ _ _ _ _ _ wa wb hi nz).impE h))

theorem rational_product (P Q J K d U : PTm n)
    (ha : Γ ⊢[PRAAx] rationalSupport P J d U) (hb : Γ ⊢[PRAAx] rationalSupport Q K d U) :
    Γ ⊢[PRAAx] rationalSupport (product P Q J K) (J+K) d U := by
  unfold rationalSupport
  ipra_enter [he,live] with [ha,hb] using
    [subst_rationalSupport,subst_product,subst_entry,subst_scalarZero,subst_regular]
  exact rational_coefficient _ _ _ _ _ _ _ ha hb (.impI (live.wk.impE
    ((product_lookup _ _ _ _ _ (Common.le_of_lt_succ he.wk)).eqTrans Prf.hyp0)))

#print axioms rational_at
#print axioms contribution_regular
#print axioms rational_coefficient
#print axioms rational_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
