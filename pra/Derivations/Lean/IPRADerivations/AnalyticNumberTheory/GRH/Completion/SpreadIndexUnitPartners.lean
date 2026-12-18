import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorSuffix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitSample

/-! # Conjugate the original entries and fix the shared unit and basis

A dictionary for the original list extends unchanged over the new
rational entries. This also accounts for the extra address at the
end of the sample pool. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length append append_length extendByIdentity stores stores_append stores_right stores_self)
open GaussianRationalMonicReduction (singleton singleton_length)
open RationalConstantMatrix (segment segment_length)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (a : Data 1) (L r Y u i D R : PTm 1)

def unitBasisList :=
  withUnitEntry a L (segment Y a.support r (pred a.degree))

def unitBasisSize := length L + one + a.support*r

def unitDictionary :=
  extendByIdentity D (length L) (succ (unitBasisSize a L r))

theorem unit_basis_size :
    Γ ⊢[PRAAx] length (unitBasisList a L r Y) ≐ unitBasisSize a L r :=
  (append_length _ _).eqTrans (congrAdd
    ((append_length _ _).eqTrans (congrAdd (.eqRefl _) (singleton_length _)))
    (segment_length _ _ _ _))

theorem unit_partners
    (hi : Γ ⊢[PRAAx] lt i a.degree)
    (p : Γ ⊢[PRAAx] prefixPartners a.generator a.degree L u i D R)
    (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] partnerDistances (pool a.generator a.degree (unitBasisList a L r Y) u)
      (unitDictionary a L r D) a.degree i R := by
  let P := append L (singleton (unitEntry a))
  let T := segment Y a.support r (pred a.degree)
  let M := unitBasisList a L r Y
  have sz := unit_basis_size (Γ := Γ) a L r Y
  have stored : Γ ⊢[PRAAx] stores M zero L :=
    stores_append _ (stores_append _ (stores_self _))
  have lo : Γ ⊢[PRAAx] lt (length L) (length M) :=
    lt_congr (.eqRefl _) sz.eqSymm (by unfold unitBasisSize; ipra_le 𝔞 a.support * 𝔞 r)
  have gap : Γ ⊢[PRAAx] length P ≐ succ (length L) :=
    (append_length _ _).eqTrans ((congrAdd (.eqRefl _) (singleton_length _)).eqTrans
      (succ_eq_add_one _).eqSymm)
  have size : Γ ⊢[PRAAx] length M ≐ length P + a.support*r :=
    (append_length _ _).eqTrans (congrAdd (.eqRefl _) (segment_length _ _ _ _))
  refine extended_partners sz stored lo ?_ p hR
  refine real_suffix_step (constant_label_at (unit_labels a L T r u) hi) ?_
  ipra_rw [← gap] using [subst_realSuffix]
  exact real_segment_suffix hi size (stores_right P T)

#print axioms unit_basis_size
#print axioms unit_partners

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
