import IPRADerivations.Algebra.FiniteSeries.ScalarJetPower
import IPRADerivations.Algebra.FiniteSeries.HenselFactorization
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar
import IPRADerivations.Algebra.FiniteSeries.ProductTop
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Foundations.CrtCoprime

/-! # A monic sequence of numbers has a monic scalar image in every packet

Let `A` be a sequence of numbers with `A_a ≡ 1` and `A_i ≡ 0` modulo `q` for
`a < i < N`: a monic polynomial of degree `a` over `ℤ/q`. Then in every monic
packet whose modulus `p` divides `q` the scalar image of `A`

* vanishes above `a` (`scalar_image_vanish`),
* has the unit at `a` (`scalar_image_top`),
* is a monic polynomial jet of degree `a` (`scalar_image_monic`).

So one fact about numbers supplies the monicity hypothesis of a scalar
polynomial in each packet where it is read. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Foundations.CrtCoprime (remdvd)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open MonicCoefficients (monic_unit_action)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The scalar image of a sequence that vanishes modulo `q` above `a` vanishes above `a`. -/
theorem scalar_image_vanish (p q F N A a : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    Γ ⊢[PRAAx] jetVanishAbove p F N (scalarImage p F N A) a := by
  unfold jetVanishAbove
  ipra_enter [hi,ha] with [hp,hq,hd] using [subst_scalarImage]
  have z := (high.allOpen.wk2.impE hi).impE ha
  refine (scalar_image_at _ _ _ _ _ hi).eqTrans (ModularCoefficients.coeff_scale_dvd _ _ _ _ hp ?_)
  exact (remdvd (Common.pos_of_one_le hp) (Common.pos_of_one_le hq) hd).eqSymm.eqTrans
    ((congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _))

omit [ModularCoefficients] in
/-- A scalar image is a reduced jet. -/
theorem scalar_image_reduced (p F N A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] jetScale p F N one (scalarImage p F N A) ≐ scalarImage p F N A := by
  refine packed_vectors_eq_of_entries N _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hp] using [subst_jetScale,subst_scalarImage]
  exact (jet_scale_at _ _ _ _ _ _ hi).eqTrans
    ((scalar_right_congr _ _ one (scalar_image_at _ _ _ _ _ hi)).eqTrans
      ((coeff_scale_one_scale _ _ _ _ hp).eqTrans (scalar_image_at _ _ _ _ _ hi).eqSymm))

variable [MonicCoefficients]

/-- The scalar image of a sequence with `A_a ≡ 1` modulo `q` has the unit at `a`. -/
theorem scalar_image_top (p q F R S N A a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one) :
    Γ ⊢[PRAAx] entry (scalarImage p F N A) a ≐ basis p F zero := by
  have pos := le_trans Common.one_le_two hp
  have hM := Common.pos_of_one_le pos
  have one_rem : Γ ⊢[PRAAx] rem one p ≐ one := (Division.div_mod_of_lt hM hp).andE₂
  have r : Γ ⊢[PRAAx] rem (entry A a) p ≐ one :=
    (remdvd hM (Common.pos_of_one_le hq) hd).eqSymm.eqTrans
      ((congrAp2 remF lead (.eqRefl p)).eqTrans one_rem)
  refine (scalar_image_at p F N A a haN).eqTrans ?_
  refine (coeff_scale_rem p F (entry A a) (basis p F zero) pos).eqTrans ?_
  exact (scale_scalar_congr p F (basis p F zero) r).eqTrans (scale_one_basis p F R S hp hF hR)

/-- The scalar image of a monic sequence of degree `a` is a monic polynomial jet of degree `a`. -/
theorem scalar_image_monic (p q F R S N A a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd p q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (haN : Γ ⊢[PRAAx] lt a N) (lead : Γ ⊢[PRAAx] rem (entry A a) q ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift q) (entry (Syn.shift A) (var 0)))) :
    Γ ⊢[PRAAx] polyMonic p F R S N (scalarImage p F N A) a := by
  have pos := le_trans Common.one_le_two hp
  have V := scalar_image_vanish p q F N A a pos hq hd high
  have degLt : Γ ⊢[PRAAx] polyDegLt p F N (scalarImage p F N A) (succ a) := by
    unfold polyDegLt
    ipra_enter [hi,ha] with [V] using [subst_jetVanishAbove,subst_scalarImage]
    exact jet_vanish_above_at _ _ _ _ _ _ V hi ha
  exact .andI haN (.andI
    (poly_trunc_of_red_deg p F N _ (succ a) pos (scalar_image_reduced p F N A pos) degLt)
    ((scalar_image_top p q F R S N A a hp hq hd hF hR haN lead).eqTrans
      (MonicCoefficients.unit_basis p F R S hp hF hR).eqSymm))

#print axioms scalar_image_vanish
#print axioms scalar_image_top
#print axioms scalar_image_monic

end LeanProofs.IPRA.Algebra.FiniteSeries
