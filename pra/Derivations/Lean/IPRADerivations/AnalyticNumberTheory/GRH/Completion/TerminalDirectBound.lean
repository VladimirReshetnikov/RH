import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorReference

/-! # Direct class entries from the two source bounds

At each embedding the response and its group coefficient have modulus
at most H. The auxiliary entry sums G such products, independently of
the translation support and the precision of the generator samples. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDirectBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open RationalArithmetic (select_zero)
open TerminalGeneratorCoordinate (direct directRows direct_term_at subst_data subst_directRows)
open TerminalGeneratorHankel (images)
open TerminalGeneratorProjection (source target)
open TerminalGeneratorReference (sources referenceClasses at_reference test)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A P m D H i c N k G X r h y j U : PTm n}

theorem target_bound (s : Γ ⊢[PRAAx] source A m D H U) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (target U m i) H one := by
  have img := s.andE₂.andE₁
  ipra_specialize img at i as b with [hi] using [images]
  exact b

theorem direct_bound (rows : Γ ⊢[PRAAx] directRows A U m D H y G)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (direct U m i y G) (G*(H*H)) one := by
  unfold direct
  ipra_qsum_bound (H*H) one [ht] with [hi,rows] using [subst_data,subst_directRows]
  ipra_scope t sh Δ shifting [U,m,i,y]
  ipra_specialize rows at t as s with [ht] using [directRows]
  exact bound_congr (direct_term_at U' m' i' y' t).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (target_bound s.andE₁ hi) (target_bound s.andE₂ hi))

theorem entry_bound (src : Γ ⊢[PRAAx] sources A P m D H c N k G X r)
    (hi : Γ ⊢[PRAAx] lt i m) (hh : Γ ⊢[PRAAx] lt h c)
    (hy : Γ ⊢[PRAAx] lt y N) (hj : Γ ⊢[PRAAx] lt j k) (ha : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] bounded (cell (entry (referenceClasses P m i c N k G X r) h) y j)
      (G*(H*H)) one := by
  have e := (at_reference P m i c N k G X r h y j hh hy hj).eqTrans
    (select_zero _ _ _ ((Common.congrSg ha).eqTrans Signum.sg_zero))
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
    (direct_bound ((test src hh hy hj).andE₂.impE ha) hi)

#print axioms target_bound
#print axioms direct_bound
#print axioms entry_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDirectBound
