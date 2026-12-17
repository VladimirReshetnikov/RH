import IPRADerivations.Algebra.FiniteSeries.ScalarDivision
import IPRADerivations.Algebra.FiniteSeries.PolyAdicExpansion

/-! # The `g`-adic expansion of a scalar polynomial, evaluated in any packet

Let `g` be a monic scalar polynomial of degree `a` and `c` a scalar polynomial
read below degree `a·D`. Then `c = Σ_{j<D} d_j · g^j` with digits `d_j` of
degree below `a`, and the digits are sequences of numbers (`adicDigits`).

`scalar_adic_expansion`: in every monic packet of modulus `q` and at every
element `X` of it,

  `c(X) = Σ_{j<D} g(X)^j · d_j(X)`,

where the right side is the tower evaluation `towerEval` at the point `g(X)`
of the jet of rows `d_j(X)` (`adicRows`).

For the tower packet `(ℤ/q)[Y]/(f₀(Y)^D − pU₀)` with `g = f₀` and `X = Y`
this writes every element as `Σ_j f₀(Y)^j · d_j(Y)`: its rows in the basis
`Y^i·f₀(Y)^j`, `i < a`, `j < D`, the form in which `TowerProduct`,
`TowerResidue` and `TowerKernel` read an element.

The expansion is `polyAdicPrefix` of `PolyAdicExpansion`, carried out for jets
over the dual numbers and transported along the scalar inclusion, as in
`ScalarDivision`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot weighted_root_lt)
open MonicCoefficients (monic_unit_action monic_eval_self)

/-- The `j`-th digit of `c`, read below degree `a·D`, in base `g`. -/
def adicDigits [Coefficients] {n : ℕ} (q S₂ N g a c D j : PTm n) :=
  constantCoordinates N (polyAdicDigit q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) a
    (polyTrunc q two N (scalarImage q two N c) (a * D)) j)
ipra_subst adicDigits [subst_constantCoordinates, subst_polyAdicDigit, subst_weightedRoot, subst_scalarImage,
  subst_polyTrunc]

/-- The parameters of a row, packed for a jet body. -/
def adicRowData {n : ℕ} (q S₂ J r s X N g a c D : PTm n) :=
  pairT (pairT (pairT q S₂) (pairT J r)) (pairT (pairT s X) (pairT (pairT N g) (pairT a (pairT c D))))
ipra_subst adicRowData

/-- The value `d_j(X)` of the digit `j`, as a function of `j`. -/
def adicRowBody [Coefficients] : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  packedEval (fstT (fstT u)) (fstT (sndT u)) (sndT (sndT u)) (fstT v) (sndT v) (fstT (sndT w))
    (adicDigits (fstT (fstT u)) (sndT (fstT u)) (fstT (fstT w)) (sndT (fstT w)) (fstT (sndT w))
      (fstT (sndT (sndT w))) (sndT (sndT (sndT w))) (var 0))

/-- The rows `d_j(X)`, `j < D`. -/
def adicRows [Coefficients] {n : ℕ} (q S₂ J r s X N g a c D : PTm n) :=
  sequence adicRowBody D (adicRowData q S₂ J r s X N g a c D)
ipra_subst adicRows [subst_sequence, subst_adicRowData]

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem adic_rows_at (q S₂ J r s X N g a c D j : PTm n) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] entry (adicRows q S₂ J r s X N g a c D) j ≐
      packedEval q J r s X a (adicDigits q S₂ N g a c D j) :=
  (sequence_decode adicRowBody hj).eqTrans
    (by ipra_eval [adicRowBody, adicRowData, subst_packedEval, subst_adicDigits])

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

/-- The transported scalar image of a monic sequence evaluates as the sequence. -/
theorem scalar_image_eval_monic (q S₂ J r s X N g a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) a) :
    Γ ⊢[PRAAx] towerEval q J r s X N
        (jetMap packedEvalBody N (packedEvalData q J r s (coeffZero q J) two) (scalarImage q two N g)) ≐
      packedEval q J r s X (succ a) g := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have pos := le_trans Common.one_le_two hq
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have hR₂ : Γ ⊢[PRAAx] lt (weightedRoot q zero zero) (pw q two) := weighted_root_lt q zero two zero pos h12
  have hom := scalar_hom q S₂ J r s hq hJ hr
  have hGt := jet_map_polyMonic packedEvalBody q two (weightedRoot q zero zero) S₂ q J r s
    (packedEvalData q J r s (coeffZero q J) two) N (scalarImage q two N g) a hq h12 hR₂ hq hJ hr hom hG
  have img := jet_map_scalar_image packedEvalBody q two (weightedRoot q zero zero) S₂ q J r s
    (packedEvalData q J r s (coeffZero q J) two) N g hq h12 hR₂ hq hJ hr hom
  have tG : Γ ⊢[PRAAx] polyTrunc q J N (scalarImage q J N g) (succ a) ≐ scalarImage q J N g :=
    (poly_trunc_congr q J N img.eqSymm (.eqRefl (succ a))).eqTrans (hGt.andE₂.andE₁.eqTrans img)
  have hd1 : Γ ⊢[PRAAx] le (succ a) N := hG.andE₁
  exact (tower_eval_congr q J r s (.eqRefl X) (.eqRefl N) img).eqTrans
    ((poly_eval_trunc_eq q J r s X N (scalarImage q J N g) (succ a) hq hJ hr hd1 tG).eqTrans
      (tower_eval_packed q J r s X (succ a) N g hq hJ hr hd1))

/-- The transported truncation of a scalar image evaluates as the sequence read below `b`. -/
theorem scalar_image_eval_trunc (q S₂ J r s X N c b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hb : Γ ⊢[PRAAx] le b N) :
    Γ ⊢[PRAAx] towerEval q J r s X N
        (jetMap packedEvalBody N (packedEvalData q J r s (coeffZero q J) two)
          (polyTrunc q two N (scalarImage q two N c) b)) ≐
      packedEval q J r s X b c := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have pos := le_trans Common.one_le_two hq
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have hR₂ : Γ ⊢[PRAAx] lt (weightedRoot q zero zero) (pw q two) := weighted_root_lt q zero two zero pos h12
  have hom := scalar_hom q S₂ J r s hq hJ hr
  have img := jet_map_scalar_image packedEvalBody q two (weightedRoot q zero zero) S₂ q J r s
    (packedEvalData q J r s (coeffZero q J) two) N c hq h12 hR₂ hq hJ hr hom
  have mapC := (jet_map_polyTrunc packedEvalBody q two (weightedRoot q zero zero) S₂ q J r s
    (packedEvalData q J r s (coeffZero q J) two) N (scalarImage q two N c) b hq h12 hR₂ hq hJ hr hom).eqTrans
      (poly_trunc_congr q J N img (.eqRefl b))
  exact (tower_eval_congr q J r s (.eqRefl X) (.eqRefl N) mapC).eqTrans
    ((poly_eval_trunc_eq q J r s X N _ b hq hJ hr hb
        (poly_trunc_idemp q J N (scalarImage q J N c) b pos)).eqTrans
      ((tower_eval_poly_trunc q J r s X N (scalarImage q J N c) b pos hJ hb).eqTrans
        ((scalar_right_congr q J one (tower_eval_packed q J r s X b N c hq hJ hr hb)).eqTrans
          (monic_eval_reduced q J r s X b c pos))))

/-- One more term of the expansion: the prefix of length `k + 1`, transported and evaluated,
is the prefix of length `k` plus `g(X)^k · d_k(X)`. -/
theorem scalar_adic_step (q S₂ J r s X N g a c D k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) a)
    (hk : Γ ⊢[PRAAx] lt (a * succ k) N) :
    let Gh := scalarImage q two N g
    let Ah := polyTrunc q two N (scalarImage q two N c) (a * D)
    let x := packedEvalData q J r s (coeffZero q J) two
    Γ ⊢[PRAAx] towerEval q J r s X N (jetMap packedEvalBody N x
        (polyAdicPrefix q two (weightedRoot q zero zero) S₂ N Gh a Ah (succ k))) ≐
      coeffAdd q J
        (towerEval q J r s X N (jetMap packedEvalBody N x
          (polyAdicPrefix q two (weightedRoot q zero zero) S₂ N Gh a Ah k)))
        (coeffMul q J r s (coeffPower q J r s (packedEval q J r s X (succ a) g) k)
          (packedEval q J r s X a (adicDigits q S₂ N g a c D k))) := by
  intro Gh Ah x
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have pos := le_trans Common.one_le_two hq
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  let R₂ := weightedRoot q zero zero
  have hR₂ : Γ ⊢[PRAAx] lt R₂ (pw q two) := weighted_root_lt q zero two zero pos h12
  have hom : Γ ⊢[PRAAx] coeffHom packedEvalBody q two R₂ S₂ q J r s x := scalar_hom q S₂ J r s hq hJ hr
  let Gt := jetMap packedEvalBody N x Gh
  let dk := polyAdicDigit q two R₂ S₂ N Gh a Ah k
  have hGt : Γ ⊢[PRAAx] polyMonic q J r s N Gt a :=
    jet_map_polyMonic packedEvalBody q two R₂ S₂ q J r s x N Gh a hq h12 hR₂ hq hJ hr hom hG
  have had : Γ ⊢[PRAAx] le (a + a * k) N :=
    le_of_lt (lt_congr (by ipra_ring : Γ ⊢[PRAAx] a * succ k ≐ a + a * k) (.eqRefl N) hk)
  have hlt : Γ ⊢[PRAAx] lt (a * k) N :=
    lt_of_le_of_lt (Common.mul_le_mul (le_refl a) (le_succ_self k)) hk
  have hN0 : Γ ⊢[PRAAx] lt zero N := lt_of_le_of_lt (zero_le _) hk
  have haN : Γ ⊢[PRAAx] le a N := le_trans (le_add_right a (a * k)) had
  have dtr : Γ ⊢[PRAAx] polyTrunc q two N dk a ≐ dk :=
    poly_adic_digit_trunc q two R₂ S₂ N Gh a Ah k hq h12 hR₂ hG
  have dtr' : Γ ⊢[PRAAx] polyTrunc q J N (jetMap packedEvalBody N x dk) a ≐ jetMap packedEvalBody N x dk :=
    (jet_map_polyTrunc packedEvalBody q two R₂ S₂ q J r s x N dk a hq h12 hR₂ hq hJ hr hom).eqSymm.eqTrans
      (jet_map_congr packedEvalBody N x dtr)
  have hGk := poly_monic_power q J r s N Gt a k hq hJ hr hN0 hGt hlt
  -- transport the recursion of the prefix
  have pre : Γ ⊢[PRAAx] jetMap packedEvalBody N x (polyAdicPrefix q two R₂ S₂ N Gh a Ah (succ k)) ≐
      jetAdd q J N (jetMap packedEvalBody N x (polyAdicPrefix q two R₂ S₂ N Gh a Ah k))
        (jetMul q J r s N (jetMap packedEvalBody N x dk) (jetPower q J r s N Gt k)) :=
    (jet_map_congr packedEvalBody N x (poly_adic_prefix_succ q two R₂ S₂ N Gh a Ah k)).eqTrans
      ((jet_map_add packedEvalBody q two R₂ S₂ q J r s x N _ _ hom).eqTrans
        (jet_add_congr q J N (.eqRefl _)
          ((jet_map_mul packedEvalBody q two R₂ S₂ q J r s x N dk _ hom).eqTrans
            (jet_mul_congr q J r s N (.eqRefl _)
              (jet_map_power packedEvalBody q two R₂ S₂ q J r s x N Gh k hom)))))
  refine (tower_eval_congr q J r s (.eqRefl X) (.eqRefl N) pre).eqTrans ?_
  refine (tower_eval_add q J r s X N _ _ pos).eqTrans (sum_congr q J (.eqRefl _) ?_)
  refine (poly_eval_mul_monic_right q J r s X N (jetMap packedEvalBody N x dk) (jetPower q J r s N Gt k)
    a (a * k) hq hJ hr hGk dtr' had).eqTrans ?_
  refine (mul_pair_congr q J r s
    (scalar_jet_eval q J r s X N dk a hq hJ hr dtr haN)
    ((poly_eval_monic_power q J r s X N Gt a k hq hJ hr hN0 hGt hlt).eqTrans
      (coeff_power_congr q J r s (scalar_image_eval_monic q S₂ J r s X N g a hq hJ hr hG) (.eqRefl k)))).eqTrans ?_
  exact coeff_mul_comm q J r s _ _ pos hJ

/-- The transported prefix of length `k ≤ D`, evaluated at `X`, is the tower evaluation at
`g(X)` of the first `k` rows. -/
theorem scalar_adic_prefix (q S₂ J r s X N g a c D k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) a)
    (hDN : Γ ⊢[PRAAx] lt (a * D) N) (hkD : Γ ⊢[PRAAx] le k D) :
    Γ ⊢[PRAAx] towerEval q J r s X N
      (jetMap packedEvalBody N (packedEvalData q J r s (coeffZero q J) two)
        (polyAdicPrefix q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) a
          (polyTrunc q two N (scalarImage q two N c) (a * D)) k)) ≐
      towerEval q J r s (packedEval q J r s X (succ a) g) k (adicRows q S₂ J r s X N g a c D) := by
  have himp : Γ ⊢[PRAAx] le k D ⟶ towerEval q J r s X N
      (jetMap packedEvalBody N (packedEvalData q J r s (coeffZero q J) two)
        (polyAdicPrefix q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) a
          (polyTrunc q two N (scalarImage q two N c) (a * D)) k)) ≐
      towerEval q J r s (packedEval q J r s X (succ a) g) k (adicRows q S₂ J r s X N g a c D) := by
    ipra_induct k using [subst_towerEval,subst_jetMap,subst_polyAdicPrefix,subst_adicRows,
      subst_packedEval,subst_scalarImage,subst_polyTrunc,subst_weightedRoot,subst_packedEvalData,
      subst_coeffZero,subst_polyMonic]
    · ipra_enter [_h0] with [hq,hJ,hr] using [subst_towerEval,subst_jetMap,subst_polyAdicPrefix,subst_adicRows,
      subst_packedEval,subst_scalarImage,subst_polyTrunc,subst_weightedRoot,subst_packedEvalData,
      subst_coeffZero,subst_polyMonic]
      letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
      have hom := scalar_hom q S₂ J r s hq hJ hr
      refine (tower_eval_congr q J r s (.eqRefl X) (.eqRefl N)
        ((jet_map_congr packedEvalBody N _ (poly_adic_prefix_zero q two (weightedRoot q zero zero) S₂ N
          (scalarImage q two N g) a (polyTrunc q two N (scalarImage q two N c) (a * D)))).eqTrans
          (jet_map_zero packedEvalBody q two (weightedRoot q zero zero) S₂ q J r s _ N hom))).eqTrans ?_
      exact (poly_eval_zero q J r s X N hq hJ hr).eqTrans (tower_eval_zero q J r s _ _).eqSymm
    · ipra_step [ih] with [hq,hJ,hr,hG,hDN] using [subst_towerEval,subst_jetMap,subst_polyAdicPrefix,subst_adicRows,
      subst_packedEval,subst_scalarImage,subst_polyTrunc,subst_weightedRoot,subst_packedEvalData,
      subst_coeffZero,subst_polyMonic]
      ipra_scope m sh Δ shifting [q, S₂, J, r, s, X, N, g, a, c, D]
      ipra_enter [hm] with [ih,hq,hJ,hr,hG,hDN] using [subst_towerEval,subst_jetMap,subst_polyAdicPrefix,subst_adicRows,
      subst_packedEval,subst_scalarImage,subst_polyTrunc,subst_weightedRoot,subst_packedEvalData,
      subst_coeffZero,subst_polyMonic]
      have hprev := ih.impE (le_trans (le_succ_self m) hm)
      have hstep : _ ⊢[PRAAx] lt (a' * succ m) N' :=
        lt_of_le_of_lt (Common.mul_le_mul (le_refl a') hm) hDN
      refine (scalar_adic_step q' S₂' J' r' s' X' N' g' a' c' D' m hq hJ hr hG hstep).eqTrans ?_
      refine Prf.eqTrans ?_ (tower_eval_succ q' J' r' s' _ m _).eqSymm
      exact sum_congr q' J' hprev (mul_pair_congr q' J' r' s' (.eqRefl _)
        (adic_rows_at q' S₂' J' r' s' X' N' g' a' c' D' m hm).eqSymm)
  exact himp.impE hkD

/-- The `g`-adic expansion of a scalar polynomial holds after evaluation at any element of
any monic packet of the same modulus. -/
theorem scalar_adic_expansion (q S₂ J r s X N g a c D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) a)
    (hDN : Γ ⊢[PRAAx] lt (a * D) N) :
    Γ ⊢[PRAAx] packedEval q J r s X (a * D) c ≐
      towerEval q J r s (packedEval q J r s X (succ a) g) D (adicRows q S₂ J r s X N g a c D) := by
  letI : UnitalCoefficients := ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have pos := le_trans Common.one_le_two hq
  have h12 : Γ ⊢[PRAAx] le one two := Common.one_le_two
  have hR₂ : Γ ⊢[PRAAx] lt (weightedRoot q zero zero) (pw q two) := weighted_root_lt q zero two zero pos h12
  have comp := (poly_adic_complete q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) a
    (polyTrunc q two N (scalarImage q two N c) (a * D)) D hq h12 hR₂ hG (le_of_lt hDN)
    (poly_trunc_idemp q two N (scalarImage q two N c) (a * D) pos)).andE₂
  refine (scalar_image_eval_trunc q S₂ J r s X N c (a * D) hq hJ hr (le_of_lt hDN)).eqSymm.eqTrans ?_
  refine (tower_eval_congr q J r s (.eqRefl X) (.eqRefl N) (jet_map_congr packedEvalBody N _ comp)).eqTrans ?_
  exact scalar_adic_prefix q S₂ J r s X N g a c D D hq hJ hr hG hDN (le_refl D)

/-- Every element of a monic packet of degree `a·D` is `Σ_{j<D} g(Y)^j · d_j(Y)` for a monic
scalar polynomial `g` of degree `a`, with digits `d_j` of degree below `a`. -/
theorem packet_adic_rows (q S₂ F R S N g a c D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hG : Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N g) a)
    (hFD : Γ ⊢[PRAAx] a * D ≐ F) (hDN : Γ ⊢[PRAAx] lt (a * D) N) :
    Γ ⊢[PRAAx] coeffScale q F one c ≐
      towerEval q F R S (packedEval q F R S (basis q F one) (succ a) g) D
        (adicRows q S₂ F R S (basis q F one) N g a c D) := by
  have hF1 := le_trans Common.one_le_two hF
  refine (monic_eval_self q F R S c hq hF hR).eqSymm.eqTrans ?_
  refine (packed_eval_congr q F R S (.eqRefl (basis q F one)) hFD.eqSymm (.eqRefl c)).eqTrans ?_
  exact scalar_adic_expansion q S₂ F R S (basis q F one) N g a c D hq hF1 hR hG hDN

#print axioms adic_rows_at
#print axioms scalar_image_eval_monic
#print axioms scalar_image_eval_trunc
#print axioms scalar_adic_step
#print axioms scalar_adic_prefix
#print axioms scalar_adic_expansion
#print axioms packet_adic_rows

end LeanProofs.IPRA.Algebra.FiniteSeries
