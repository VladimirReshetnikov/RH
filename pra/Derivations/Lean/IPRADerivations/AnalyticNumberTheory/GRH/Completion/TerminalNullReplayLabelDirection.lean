import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSitePrefix

/-! The local power and the lifted direction read the same label. The direction's column
is the global row label, which need not be the ordinal in the fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open TerminalBorderingSelectedLabel (pairedPrefix paired_prefix_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity identity_lookup)
open TerminalFillingPolynomialMinor (exponentAt subst_exponentAt scalarTable)
open GaussianRationalReciprocal (power)
open MinorSite (radix siteValues)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coordinate_congr (F : PTm n) {i j : PTm n} (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] coordinateVector F i ≐ coordinateVector F j := by
  ipra_congr (coordinateVector (var 0) (var 1) : PTm 2) with [.eqRefl F,e] using [subst_coordinateVector]

variable (a : FamilyNetwork n)

theorem direction_at (s r k : PTm n)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r a.m) (hk : Γ ⊢[PRAAx] lt k a.N) :
    Γ ⊢[PRAAx] cell (entry a.directions s) k r ≐ coordinateVector a.degree
      (siteWeight a.p a.J a.spacing s * pw (radix a.records s) (pairT r k)) := by
  have site := radix_site a.p a.J a.spacing (tupleRadices a.records a.Q) a.degree a.m a.N a.Q s hs
  refine (entry_congr (entry_congr site (.eqRefl k)) (.eqRefl r)).eqTrans ?_
  refine (kronecker_first a.p (siteShift a.J a.spacing s) (entry (tupleRadices a.records a.Q) s)
    a.degree a.m a.N r k hr hk).eqTrans ?_
  exact coordinate_congr a.degree (congrMul (.eqRefl (siteWeight a.p a.J a.spacing s))
      (congrPw (tuple_radix_at a.records a.Q s hs) (.eqRefl (pairT r k))))

theorem labeled_direction (E s r i k : PTm n)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hi : Γ ⊢[PRAAx] lt i a.m) (hk : Γ ⊢[PRAAx] lt k a.N)
    (label : Γ ⊢[PRAAx] cell E r k ≐ pairT i k) :
    Γ ⊢[PRAAx] cell (entry a.directions s) k i ≐ coordinateVector a.degree
      (siteWeight a.p a.J a.spacing s * exponentAt E (radix a.records s) r k) := by
  refine (direction_at a s i k hs hi hk).eqTrans ?_
  exact coordinate_congr a.degree (congrMul (.eqRefl (siteWeight a.p a.J a.spacing s))
      (congrPw (.eqRefl (radix a.records s)) label.eqSymm))

theorem paired_direction (E R s r k : PTm n)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r a.m)
    (hc : Γ ⊢[PRAAx] lt k a.m) (hk : Γ ⊢[PRAAx] lt k a.N)
    (pairs : Γ ⊢[PRAAx] pairedPrefix E R a.m) (hi : Γ ⊢[PRAAx] lt (entry R r) a.m) :
    Γ ⊢[PRAAx] cell (entry a.directions s) k (entry R r) ≐ coordinateVector a.degree
      (siteWeight a.p a.J a.spacing s * exponentAt E (radix a.records s) r k) :=
  labeled_direction a E s r _ k hs hi hk (paired_prefix_at _ _ _ _ _ pairs hr hc)

theorem identity_direction (E s r k : PTm n)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r a.m)
    (hc : Γ ⊢[PRAAx] lt k a.m) (hk : Γ ⊢[PRAAx] lt k a.N)
    (pairs : Γ ⊢[PRAAx] pairedPrefix E (identity a.m) a.m) :
    Γ ⊢[PRAAx] cell (entry a.directions s) k r ≐ coordinateVector a.degree
      (siteWeight a.p a.J a.spacing s * exponentAt E (radix a.records s) r k) :=
  labeled_direction a E s r r k hs hr hk ((paired_prefix_at _ _ _ _ _ pairs hr hc).eqTrans
    (congrPairT (identity_lookup _ _ hr) (.eqRefl _)))

theorem scalar_at (E b m Q z s r k : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (entry (siteValues E b m Q z) s) r k ≐ power z (exponentAt (entry E s) b r k) :=
  (entry_congr (entry_congr (MinorSite.site_values_at _ _ _ _ _ _ hs) (.eqRefl r)) (.eqRefl k)).eqTrans
    (TerminalFillingPolynomialMinor.scalar_at _ _ _ _ _ _ hr hk)

#print axioms direction_at
#print axioms labeled_direction
#print axioms paired_direction
#print axioms identity_direction
#print axioms scalar_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLabel
