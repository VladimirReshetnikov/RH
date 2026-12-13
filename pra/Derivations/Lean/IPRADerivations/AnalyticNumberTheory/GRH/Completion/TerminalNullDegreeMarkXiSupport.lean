import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkRationalOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffXi

/-! The actual sum of powers of couplings preserves marked support
despite padding each power and truncating the sum to the input width. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside)
open RationalPolynomialPowers (power)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_right)
open TerminalJetChain (sum_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def supportedFamily (A N m d U : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ rationalSupport (entry (Syn.shift A) (var 0))
    (Syn.shift N) (Syn.shift d) (Syn.shift U))
ipra_subst supportedFamily [Syn.shift_subst,Syn.subst_shift,subst_entry,subst_rationalSupport]

theorem supported_family_at (A N m d U i : PTm n)
    (h : Γ ⊢[PRAAx] supportedFamily A N m d U) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalSupport (entry A i) N d U := by
  ipra_elim h at i with [hi] using [supportedFamily,subst_entry,subst_rationalSupport]

theorem xi_inactive (p N A J B i k d U : PTm n)
    (ha : Γ ⊢[PRAAx] rationalSupport (entry A i) N d U)
    (small : Γ ⊢[PRAAx] lt k (cutoff d U))
    (bad : Γ ⊢[PRAAx] neg (marked d U (digits d U k) ≐ k)) :
    Γ ⊢[PRAAx] xiTerm p N A J B i k ≐ scalarZero := by
  let b := pw p (entry J i)
  let P := power (entry A i) N b
  ipra_cases (lt_or_le k (succ (b*N))) as [ok,big] with [ha,small,bad]
  · ipra_cases (eq_or_ne (entry P k) scalarZero) as [z,nz] with [ha,small,bad,ok]
    · exact (multiply_congr (.eqRefl _) ((padded_inside _ _ _ ok).eqTrans z)).eqTrans
        (multiply_zero_right _)
    exact .botE _ (bad.impE ((rational_at _ _ _ _ _ (rational_power _ _ _ _ b ha) ok nz).impE small))
  · exact (multiply_congr (.eqRefl _) (padded_outside _ _ _ big)).eqTrans (multiply_zero_right _)

theorem xi_read_regular (p N A J B m k d U : PTm n)
    (ha : Γ ⊢[PRAAx] supportedFamily A N m d U) (hk : Γ ⊢[PRAAx] lt k (succ N))
    (live : Γ ⊢[PRAAx] neg (entry (xiTable p N A J B m) k ≐ scalarZero))
    (small : Γ ⊢[PRAAx] lt k (cutoff d U)) :
    Γ ⊢[PRAAx] marked d U (digits d U k) ≐ k := by
  ipra_cases (eq_or_ne (marked d U (digits d U k)) k) as [yes,no] with [ha,hk,live,small]
  · exact yes
  refine .botE _ (live.impE ((xi_at _ _ _ _ _ _ _ hk).eqTrans (sum_of_zero _ _ _ ?_)))
  ipra_enter [hi] with [ha,small,no] using [subst_pairT,subst_xiData,subst_supportedFamily,
    subst_scalarZero,subst_cutoff,subst_marked,subst_digits]
  exact (xi_body_at _ _ _ _ _ _ _).eqTrans
    (xi_inactive _ _ _ _ _ _ _ _ _ (supported_family_at _ _ _ _ _ _ ha hi) small no)

theorem rational_xi (p N A J B m d U : PTm n)
    (ha : Γ ⊢[PRAAx] supportedFamily A N m d U) :
    Γ ⊢[PRAAx] rationalSupport (xiTable p N A J B m) N d U := by
  unfold rationalSupport regular
  ipra_enter [hk,live,small] with [ha] using [subst_supportedFamily,subst_entry,subst_xiTable,
    subst_scalarZero,subst_cutoff,subst_marked,subst_digits]
  exact xi_read_regular _ _ _ _ _ _ _ _ _ ha hk live small

#print axioms supported_family_at
#print axioms xi_inactive
#print axioms xi_read_regular
#print axioms rational_xi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
