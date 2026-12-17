import IPRADerivations.Algebra.FiniteSeries.ScalarInclusion
import IPRADerivations.Algebra.FiniteSeries.ScalarPackedEval
import IPRADerivations.Algebra.FiniteSeries.HenselFactorization
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # Division of scalar polynomials, evaluated in any packet

Let `g` and `c` be sequences of numbers, read as polynomials with coefficients
in `ℤ/q`, with `g` monic of degree `d`. Division with remainder is carried out
for jets over the dual numbers `(ℤ/q)[ε]/(ε²)` and transported along the scalar
inclusion of `ScalarInclusion`. The transported quotient and remainder have
scalar entries, so they are the scalar images of two sequences of numbers,
`scalarQuotient` and `scalarRemainder`.

`scalar_division`: in every monic packet of modulus `q` and at every element
`X` of it,

  `c(X) = t(X) · g(X) + a(X)`,   `deg t < m`,  `deg a < d`,

where `c` is read below degree `d + m`. Nothing is asked of the packet or of
`X`, so the same two sequences serve every packet at once. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open MonicCoefficients (monic_unit_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The constant coordinate of the entry of a jet. -/
def constantCoordinateBody : PTm 2 := entry (entry (var 1) (var 0)) zero

/-- The sequence of constant coordinates of the entries of a jet. -/
def constantCoordinates (N P : PTm n) := sequence constantCoordinateBody N P
ipra_subst constantCoordinates [subst_sequence]

theorem constant_coordinates_at (N P i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (constantCoordinates N P) i ≐ entry (entry P i) zero :=
  (sequence_decode constantCoordinateBody hi).eqTrans (by ipra_eval [constantCoordinateBody,subst_entry])

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

/-- A coefficient homomorphism sends the scalar image of a sequence of numbers to
the scalar image of the same sequence. -/
theorem jet_map_scalar_image_at (φ : PTm 2) (Q D R S p I r s x N c i : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le one I) (hr : Γ ⊢[PRAAx] lt r (pw p I))
    (hom : Γ ⊢[PRAAx] coeffHom φ Q D R S p I r s x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetMap φ N x (scalarImage Q D N c)) i ≐ entry (scalarImage p I N c) i := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have ub : Γ ⊢[PRAAx] inst2 φ (basis Q D zero) x ≐ basis p I zero :=
    (congrInst2 φ (MonicCoefficients.unit_basis Q D R S hQ hD hR).eqSymm (.eqRefl x)).eqTrans
      (hom.andE₂.andE₁.eqTrans (MonicCoefficients.unit_basis p I r s hp hI hr))
  refine (jet_map_at φ N x _ i hi).eqTrans ?_
  refine (congrInst2 φ (scalar_image_at Q D N c i hi) (.eqRefl x)).eqTrans ?_
  refine (coeff_map_scale_of_hom φ Q D R S p I r s x (entry c i) (basis Q D zero)
    hQ hD hR hp hI hr hom).eqTrans ?_
  exact (scalar_right_congr p I (entry c i) ub).eqTrans (scalar_image_at p I N c i hi).eqSymm

theorem jet_map_scalar_image (φ : PTm 2) (Q D R S p I r s x N c : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le one I) (hr : Γ ⊢[PRAAx] lt r (pw p I))
    (hom : Γ ⊢[PRAAx] coeffHom φ Q D R S p I r s x) :
    Γ ⊢[PRAAx] jetMap φ N x (scalarImage Q D N c) ≐ scalarImage p I N c := by
  refine packed_vectors_eq_of_entries N _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hQ,hD,hR,hp,hI,hr,hom] using [subst_jetMap,subst_scalarImage,subst_coeffHom,pw]
  exact jet_map_scalar_image_at φ _ _ _ _ _ _ _ _ _ _ _ (var 0) hQ hD hR hp hI hr hom hi

omit [ModularCoefficients] [CoordinateCoefficients] in
/-- The scalar inclusion of the dual numbers sends a jet to the scalar image of
its constant coordinates. -/
theorem scalar_jet_image_at (q J r s N P i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetMap packedEvalBody N (packedEvalData q J r s (coeffZero q J) two) P) i ≐
      entry (scalarImage q J N (constantCoordinates N P)) i := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_map_at packedEvalBody N _ P i hi).eqTrans ?_
  refine (monic_eval_at q J r s (coeffZero q J) two (entry P i)).eqTrans ?_
  refine (scalar_hom_value q J r s (entry P i) pos).eqTrans ?_
  refine (scalar_right_congr q J _ (MonicCoefficients.unit_basis q J r s hq hJ hr)).eqTrans ?_
  exact (scale_scalar_congr q J _ (constant_coordinates_at N P i hi).eqSymm).eqTrans
    (scalar_image_at q J N _ i hi).eqSymm

omit [ModularCoefficients] [CoordinateCoefficients] in
theorem scalar_jet_image (q J r s N P : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)) :
    Γ ⊢[PRAAx] jetMap packedEvalBody N (packedEvalData q J r s (coeffZero q J) two) P ≐
      scalarImage q J N (constantCoordinates N P) := by
  refine packed_vectors_eq_of_entries N _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hq,hJ,hr] using [subst_jetMap,subst_scalarImage,subst_constantCoordinates,
    subst_packedEvalData,subst_coeffZero,pw]
  exact scalar_jet_image_at _ _ _ _ _ _ (var 0) hq hJ hr hi

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
/-- Evaluation below the truncation degree does not see the truncation. -/
theorem tower_eval_poly_trunc (q F R S X N A b : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] towerEval q F R S X b (polyTrunc q F N A b) ≐
      coeffScale q F one (towerEval q F R S X b A) := by
  refine tower_eval_scale_rows q F R S X b one _ A hq hF ?_
  ipra_enter [hj] with [hq,hb] using [subst_polyTrunc]
  ipra_scope j sh Δ shifting [q, F, N, A, b]
  exact (scalar_right_congr q' F' one
    (poly_trunc_low q' F' N' A' b' j (lt_of_lt_of_le hj hb) hj)).eqTrans
      (coeff_scale_one_scale q' F' one (entry A' j) hq)

/-- The transported jet of a truncated jet over the dual numbers, evaluated at `X`,
is the packed evaluation of its constant coordinates. -/
theorem scalar_jet_eval (q J r s X N P b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hP : Γ ⊢[PRAAx] polyTrunc q two N P b ≐ P) (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] towerEval q J r s X N
        (jetMap packedEvalBody N (packedEvalData q J r s (coeffZero q J) two) P) ≐
      packedEval q J r s X b (constantCoordinates N P) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have pos := le_trans Common.one_le_two hq
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have hR₂ : Γ ⊢[PRAAx] lt (weightedRoot q zero zero) (pw q two) := weighted_root_lt q zero two zero pos h12
  have hom := scalar_hom q zero J r s hq hJ hr
  have tP := (jet_map_polyTrunc packedEvalBody q two (weightedRoot q zero zero) zero q J r s
    (packedEvalData q J r s (coeffZero q J) two) N P b hq h12 hR₂ hq hJ hr hom).eqSymm.eqTrans
      (jet_map_congr packedEvalBody N _ hP)
  refine (poly_eval_trunc_eq q J r s X N _ b hq hJ hr hb tP).eqTrans ?_
  exact (tower_eval_congr q J r s (.eqRefl X) (.eqRefl b) (scalar_jet_image q J r s N P hq hJ hr)).eqTrans
    (tower_eval_packed q J r s X b N (constantCoordinates N P) hq hJ hr hb)

/-- The quotient of `c`, read below degree `d + m`, by the monic `g` of degree `d`. -/
def scalarQuotient (q S₂ N g d c m : PTm n) :=
  constantCoordinates N (polyDivQ q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) d
    (polyTrunc q two N (scalarImage q two N c) (d + m)) m)

/-- The remainder of `c`, read below degree `d + m`, by the monic `g` of degree `d`. -/
def scalarRemainder (q S₂ N g d c m : PTm n) :=
  constantCoordinates N (polyDivR q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) d
    (polyTrunc q two N (scalarImage q two N c) (d + m)) m)

/-- Division with remainder of scalar polynomials holds after evaluation at any
element of any monic packet of the same modulus. -/
theorem scalar_division (q S₂ J r s X N g d c m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) d)
    (size : Γ ⊢[PRAAx] le (succ (d + m)) N) :
    Γ ⊢[PRAAx] packedEval q J r s X (d + m) c ≐
      coeffAdd q J
        (coeffMul q J r s (packedEval q J r s X m (scalarQuotient q S₂ N g d c m))
          (packedEval q J r s X (succ d) g))
        (packedEval q J r s X d (scalarRemainder q S₂ N g d c m)) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have pos := le_trans Common.one_le_two hq
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  let R₂ := weightedRoot q zero zero
  have hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q two) := weighted_root_lt q zero two zero pos h12
  let x := packedEvalData q J r s (coeffZero q J) two
  have hom : Γ ⊢[PRAAx] coeffHom packedEvalBody q two R₂ S₂ q J r s x := scalar_hom q S₂ J r s hq hJ hr
  let Gh := scalarImage q two N g
  let C0 := scalarImage q two N c
  let Ch := polyTrunc q two N C0 (d + m)
  have hds : Γ ⊢[PRAAx] le (d + m) N := le_trans (le_succ_self _) size
  have hdN : Γ ⊢[PRAAx] le d N := le_trans (le_add_right d m) hds
  have hmN : Γ ⊢[PRAAx] le m N := le_trans (le_add_left m d) hds
  have hd1 : Γ ⊢[PRAAx] le (succ d) N :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] succ d + m ≐ succ (d + m))
      (le_add_right (succ d) m)) size
  have hab : Γ ⊢[PRAAx] le (m + succ d) N :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] succ (d + m) ≐ m + succ d) (.eqRefl N) size
  have hC : Γ ⊢[PRAAx] polyTrunc q two N Ch (d + m) ≐ Ch := poly_trunc_idemp q two N C0 (d + m) pos
  let Qh := polyDivQ q two R₂ S₂ N Gh d Ch m
  let Rh := polyDivR q two R₂ S₂ N Gh d Ch m
  have spec : Γ ⊢[PRAAx] polyTrunc q two N Qh m ≐ Qh ⋏ polyTrunc q two N Rh d ≐ Rh ⋏
      Ch ≐ jetAdd q two N (jetMul q two R₂ S₂ N Qh Gh) Rh :=
    poly_div_spec q two R₂ S₂ N Gh d Ch m hq h12 hR₂ hG hC hds
  -- the division identity, transported to the packet
  have E1 : Γ ⊢[PRAAx] jetMap packedEvalBody N x Ch ≐
      jetAdd q J N (jetMul q J r s N (jetMap packedEvalBody N x Qh) (jetMap packedEvalBody N x Gh))
        (jetMap packedEvalBody N x Rh) :=
    (jet_map_congr packedEvalBody N x spec.andE₂.andE₂).eqTrans
      ((jet_map_add packedEvalBody q two R₂ S₂ q J r s x N _ Rh hom).eqTrans
        (jet_add_congr q J N (jet_map_mul packedEvalBody q two R₂ S₂ q J r s x N Qh Gh hom) (.eqRefl _)))
  have tr (P b : PTm n) (hP : Γ ⊢[PRAAx] polyTrunc q two N P b ≐ P) :
      Γ ⊢[PRAAx] polyTrunc q J N (jetMap packedEvalBody N x P) b ≐ jetMap packedEvalBody N x P :=
    (jet_map_polyTrunc packedEvalBody q two R₂ S₂ q J r s x N P b hq h12 hR₂ hq hJ hr hom).eqSymm.eqTrans
      (jet_map_congr packedEvalBody N x hP)
  have tQ := tr Qh m spec.andE₁
  have tG := tr Gh (succ d) hG.andE₂.andE₁
  have ev := (tower_eval_congr q J r s (.eqRefl X) (.eqRefl N) E1).eqTrans
    ((tower_eval_add q J r s X N _ _ pos).eqTrans
      (sum_congr q J (poly_eval_mul q J r s X N _ _ m (succ d) hq hJ hr hab tQ tG) (.eqRefl _)))
  -- the four evaluations
  have eQ := scalar_jet_eval q J r s X N Qh m hq hJ hr spec.andE₁ hmN
  have eR := scalar_jet_eval q J r s X N Rh d hq hJ hr spec.andE₂.andE₁ hdN
  have imgG := jet_map_scalar_image packedEvalBody q two R₂ S₂ q J r s x N g hq h12 hR₂ hq hJ hr hom
  have tG' : Γ ⊢[PRAAx] polyTrunc q J N (scalarImage q J N g) (succ d) ≐ scalarImage q J N g :=
    (poly_trunc_congr q J N imgG.eqSymm (.eqRefl (succ d))).eqTrans (tG.eqTrans imgG)
  have eG : Γ ⊢[PRAAx] towerEval q J r s X N (jetMap packedEvalBody N x Gh) ≐
      packedEval q J r s X (succ d) g :=
    (tower_eval_congr q J r s (.eqRefl X) (.eqRefl N) imgG).eqTrans
      ((poly_eval_trunc_eq q J r s X N (scalarImage q J N g) (succ d) hq hJ hr hd1 tG').eqTrans
        (tower_eval_packed q J r s X (succ d) N g hq hJ hr hd1))
  have imgC := jet_map_scalar_image packedEvalBody q two R₂ S₂ q J r s x N c hq h12 hR₂ hq hJ hr hom
  have mapC : Γ ⊢[PRAAx] jetMap packedEvalBody N x Ch ≐
      polyTrunc q J N (scalarImage q J N c) (d + m) :=
    (jet_map_polyTrunc packedEvalBody q two R₂ S₂ q J r s x N C0 (d + m) hq h12 hR₂ hq hJ hr hom).eqTrans
      (poly_trunc_congr q J N imgC (.eqRefl (d + m)))
  have eC : Γ ⊢[PRAAx] towerEval q J r s X N (jetMap packedEvalBody N x Ch) ≐
      packedEval q J r s X (d + m) c :=
    (tower_eval_congr q J r s (.eqRefl X) (.eqRefl N) mapC).eqTrans
      ((poly_eval_trunc_eq q J r s X N _ (d + m) hq hJ hr hds
          (poly_trunc_idemp q J N (scalarImage q J N c) (d + m) pos)).eqTrans
        ((tower_eval_poly_trunc q J r s X N (scalarImage q J N c) (d + m) pos hJ hds).eqTrans
          ((scalar_right_congr q J one (tower_eval_packed q J r s X (d + m) N c hq hJ hr hds)).eqTrans
            (monic_eval_reduced q J r s X (d + m) c pos))))
  exact eC.eqSymm.eqTrans (ev.eqTrans (sum_congr q J (mul_pair_congr q J r s eQ eG) eR))

#print axioms jet_map_scalar_image
#print axioms scalar_jet_image
#print axioms scalar_jet_eval
#print axioms scalar_division

end LeanProofs.IPRA.Algebra.FiniteSeries
