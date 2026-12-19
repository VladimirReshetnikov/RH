import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAddressComposition

/-! # Decoding a reflected template with a fixed dictionary -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (long short)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (subst_table)
open RationalAddressMap (fixesLookup subst_fixesLookup identity_fixes)
open RationalArithmetic (select_one select_zero)
open RationalTableExt (sameList table_ext sameCells)
open TableAddress (addresses)
open TerminalThetaPolynomial (withSupport subst_withSupport assemble_selected assemble_auxiliary)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W A D p c j k r T : PTm n}

private theorem selected_input (W N G X : PTm n) {U V : PTm n} (e : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] selected W U N G X ≐ selected W V N G X := by
  ipra_rw [e] using [subst_selected]

private theorem support_input (T X j : PTm n) {U V : PTm n} (e : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] withSupport U T X j ≐ withSupport V T X j := by
  ipra_rw [e] using [subst_withSupport]

private theorem direct_input (W N G : PTm n) {U V : PTm n} (e : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] direct W U N G ≐ direct W V N G := by
  ipra_rw [e] using [subst_direct]

theorem fixed_packet (P N G X o : PTm n)
    (ok : Γ ⊢[PRAAx] fixesLookup W (redirect A D))
    (hr : Γ ⊢[PRAAx] le r k) (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) :
    let Q := fun U => cell (packetsAt W U c N k G X r o) p j
    Γ ⊢[PRAAx] Q (reflectedPackets A D P c k N G X r) ≐ Q P := by
  intro Q
  let M := reflectedPackets A D P c k N G X r
  have read (U : PTm n) := column_at W (basisPackets U c k X r o) c N k G X r p j hp hj
  refine (read M).eqTrans (Prf.eqTrans ?_ (read P).eqSymm)
  unfold column basisPackets
  ipra_cases lt_or_le j r as [early,late] with [ok,hr,hp,hj]
  · have h := short _ _ early
    have e := (reflected_at A D P N G X r hp (lt_of_le_of_lt (zero_le _) hj)).eqTrans
      (select_one _ _ _ (short _ _ (lt_of_le_of_lt (zero_le _) early)))
    refine (select_one _ _ _ h).eqTrans (Prf.eqTrans ?_ (select_one _ _ _ h).eqSymm)
    have left := (assemble_selected M (addresses o X r) X hp hr early).eqTrans
      (support_input (addresses o X r) X j e)
    have right := assemble_selected P (addresses o X r) X hp hr early
    exact (selected_input W N G X left).eqTrans ((attached_after _ _ _ _ _ _ ok).eqTrans
      (selected_input W N G X right).eqSymm)
  · have h := long _ _ late
    have e := (reflected_at A D P N G X r hp hj).eqTrans (select_zero _ _ _ h)
    refine (select_zero _ _ _ h).eqTrans (Prf.eqTrans ?_ (select_zero _ _ _ h).eqSymm)
    have left := (assemble_auxiliary M (addresses o X r) X hp hj late).eqTrans e
    have right := assemble_auxiliary P (addresses o X r) X hp hj late
    exact (direct_input W N G left).eqTrans ((direct_after _ _ _ ok).eqTrans
      (direct_input W N G right).eqSymm)

theorem fixed_packets (P c N G X o : PTm n)
    (ok : Γ ⊢[PRAAx] fixesLookup W (redirect A D)) (hr : Γ ⊢[PRAAx] le r k) :
    Γ ⊢[PRAAx] packetsAt W (reflectedPackets A D P c k N G X r) c N k G X r o ≐
      packetsAt W P c N k G X r o := by
  apply table_ext
  unfold sameCells sameList
  ipra_enter [hp,hj] with [ok,hr] using [subst_packetsAt,subst_reflectedPackets,subst_fixesLookup,
    subst_redirect,subst_table,subst_entry]
  exact fixed_packet _ _ _ _ _ ok hr hp hj

theorem identity_packets (P c N G X o : PTm n)
    (size : Γ ⊢[PRAAx] fstT W ≐ T) (hr : Γ ⊢[PRAAx] le r k) :
    let M := reflectedPackets (pairT T zero) (identity (succ T)) P c k N G X r
    Γ ⊢[PRAAx] packetsAt W M c N k G X r o ≐ packetsAt W P c N k G X r o :=
  fixed_packets _ _ _ _ _ _ (identity_fixes size) hr

#print axioms fixed_packet
#print axioms fixed_packets
#print axioms identity_packets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
