import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialAddress

/-! Each coordinate of the lifted determinant is the signed sum of
retained words at that spaced polynomial address. The signs are taken
at the full requested precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueDeterminant (signTerm subst_signTerm residue_determinant_as_signed_sum_at)
open TerminalBorderingCofactorCoefficient (retainedLabelRange subst_retainedLabelRange)
open TerminalFillingPolynomialMinor (termAddress subst_termAddress)
open private retained_label_range_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingCofactorCoefficient
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedAddress (q R E b m l s : PTm n) :=
  signTerm q m s * eqb l (R * termAddress E b m (wordCode m s) m)
ipra_subst signedAddress [subst_signTerm,subst_eqb,subst_termAddress,subst_wordCode]

def addressParams (q R E b m l : PTm n) :=
  pairT (pairT q R) (pairT (pairT E b) (pairT m l))
ipra_subst addressParams

def signedAddressBody : PTm 2 :=
  let x := fstT (var 1)
  let y := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  signedAddress (fstT x) (sndT x) (fstT y) (sndT y) (fstT z) (sndT z) (var 0)

theorem signed_address_at (q R E b m l s : PTm n) :
    Γ ⊢[PRAAx] inst2 signedAddressBody s (addressParams q R E b m l) ≐ signedAddress q R E b m l s := by
  ipra_eval [signedAddressBody,addressParams,subst_signedAddress]

def addressSum (q R E b m l : PTm n) :=
  ap2 (sumF signedAddressBody) (count m) (addressParams q R E b m l)
ipra_subst addressSum [subst_count,subst_addressParams]

theorem monomial_det_at (p F S H J E T m N l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (hm : Γ ⊢[PRAAx] le m T) (labels : Γ ⊢[PRAAx] retainedLabelRange E m N)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] entry (liftDet p F S H (monomialMatrix p F J (succ T) E m) m) l ≐
      rem (addressSum q (pw p J) E (succ T) m l) q := by
  intro q
  let P := liftPacket p F S H
  let A := monomialMatrix p F J (succ T) E m
  have fields := lift_fields (Γ := Γ) p F S H
  have live := lt_congr (.eqRefl _) fields.andE₂.eqSymm hl
  refine .eqTrans ?_ (congrAp2 remF (.eqRefl _) fields.andE₁)
  apply residue_determinant_as_signed_sum_at signedAddressBody (modulus P)
    (productTable P (liftTensor p F H)) (width P) (unit P) A m l
    (addressParams q (pw p J) E (succ T) m l) live
  dsimp only [A,P,q]
  ipra_enter [hs] with [hp,hF,hm,labels,hl] using [Fermat.subst_prime,subst_retainedLabelRange,
    subst_count,subst_addressParams,subst_monomialMatrix,subst_liftPacket,subst_liftTensor,
    subst_productTable,subst_unit,width,modulus]
  ipra_scope s sh Δ shifting [p,F,S,H,J,E,T,m,N,l]
  have range := retained_label_range_at E' m' N' s labels hs
  have term := monomial_term_at p' F' S' H' J' E' T' m' s N' l' hp hF hm range hl
  have sign : Δ ⊢[PRAAx] signTerm (pw p' (succ H')) m' s ≐
      signTerm (modulus (liftPacket p' F' S' H')) m' s := by
    ipra_rw [(lift_fields (Γ := Δ) p' F' S' H').andE₁] using [subst_signTerm]
  exact (signed_address_at _ _ _ _ _ _ _).eqTrans (congrMul sign term.eqSymm)

#print axioms signed_address_at
#print axioms monomial_det_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
