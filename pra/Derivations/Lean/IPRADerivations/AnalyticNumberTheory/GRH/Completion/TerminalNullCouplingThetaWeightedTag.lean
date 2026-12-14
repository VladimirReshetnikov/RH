import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaContributionResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSourceFrequency

/-! Match one tuple in the finite exponential to its slot in the original coefficient program. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open private scale_by_zero from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyVector
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open MinorSubst (degreeWord)
open LeanProofs.IPRA.Foundations.BlockedSum (offset_block_at block_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scale_frequency (q F T : PTm n) {r s : PTm n} (h : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] scalarVector q F r T ≐ scalarVector q F s T := by
  ipra_rw [h] using [subst_scalarVector]

theorem weighted_tag {Γ : List (Fm PTm 1)} (a : FamilyNetwork 1) (b D d F R S X V W Λ j l L E J z : PTm 1)
    (hp : Γ ⊢[PRAAx] prime a.p) (perm : Γ ⊢[PRAAx] a.permutation)
    (hq : Γ ⊢[PRAAx] le two (pw a.p (d+d))) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw a.p (d+d)) F))
    (wj : Γ ⊢[PRAAx] degreeWord d (volume a.Q b a.m) j d)
    (hE : Γ ⊢[PRAAx] lt E (pw a.r L))
    (hJ : Γ ⊢[PRAAx] lt J (pw d L)) (hL : Γ ⊢[PRAAx] lt L (succ (quo d two)))
    (hl : Γ ⊢[PRAAx] lt l F) (hz : Γ ⊢[PRAAx] lt z (span d (volume a.Q b a.m))) :
    let q := pw a.p (d+d)
    let U := volume a.Q b a.m
    let N := wordLength d U
    let H := degreeFactor q F R S X V D d
    let t := FiniteSeries.wordIndex d U j d
    let Y := xiProduct a.p d a.Q b a.m a.edges a.forward Λ q F R S a.r L J E
    let T := jetPiece a.p (d+d) F R S X d N L Y
    let f := wordTermData d U q F R S W T
    let g := boxBody a b D d F R S X V W Λ j l
    let x := pairT j (var 0)
    let i := span d U * (span a.r d * (span d d * L + J) + E)
    Γ ⊢[PRAAx] jetRead q F R S H t l (inst2 wordTermBody z f) ≐
      rem (inst2 (offB g) z (pairT i x)) q := by
  intro q U N H t Y T f g x i
  have len := le_trans (Common.le_of_lt_succ hL) (Division.quo_le_self Common.two_pos)
  have spanE := fits_span _ _ _ _ len hE
  have spanJ := fits_span _ _ _ _ len hJ
  let A := digitRows a.r L E
  let B := digitRows d L J
  refine (weighted_term a b D d F R S X V W Λ j l L E J z hp perm hq hF hR wj hE).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAp2 remF (inst2_offB_pair g z i x).eqSymm (.eqRefl q))
  ipra_cases (eq_or_ne (cost a.p a.r d U a.edges L E J z) d) as [good,bad] with
    [hp,perm,hq,hF,hR,wj,hE,hJ,hl,hz,spanE,spanJ]
  · have s := summand_tag a b D d F R S X V W Λ j l L E J z spanE spanJ hz
      (.andI hE (.andI hJ good))
    have e := source_frequency a b d A B L z (prefDegree d U z) j good
    refine (entry_congr (scale_frequency q F _ e.eqSymm) (.eqRefl l)).eqTrans ?_
    exact (contribution_residue a b D d F R S X V W Λ j l L A B z hq hF hR hl).eqTrans
      (congrAp2 remF s.eqSymm (.eqRefl q))
  · have s := summand_tag_off a b D d F R S X V W Λ j l L E J z spanE spanJ hz
      (.impI (bad.wk.impE Prf.hyp0.andE₂.andE₂))
    have e := coupling_frequency_miss a b d L A B z (prefDegree d U z) j hp perm
      (list_labels _ _ _ hE) (pref_word _ _ _ hz) wj bad
    refine (entry_congr ((scale_frequency q F _ e).eqTrans (scale_by_zero q F _))
      (.eqRefl l)).eqTrans ?_
    exact (zero_coordinates_at _ _ _ (packed_zero_coordinates q F) hl).eqTrans
      ((congrAp2 remF s (.eqRefl q)).eqTrans (rem_zero q)).eqSymm

#print axioms weighted_tag

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
