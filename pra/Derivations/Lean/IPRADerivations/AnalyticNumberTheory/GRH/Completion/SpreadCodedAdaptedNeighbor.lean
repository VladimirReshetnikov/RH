import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianAdaptedSplitNeighbor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedTraceFamily

/-! # Adapted neighbors of the cyclotomic tower

Apply the general adapted-basis and determinant laws from
`GaussianAdaptedSplitNeighbor` to the trace family. The tower
specializations eliminate the conductor from the search bounds.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedAdaptedNeighbor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open ComplexLogarithmRemainder (oneCode)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qzero qmul ofGaussian)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianScalarDeterminant (scalarDet)
open RationalSupMetric (numeratorOf)
open SpreadCodedCyclotomicGramInverse
  (ordinaryCycForm towerAlpha towerBeta towerLattice iterModulus
   tower_modulus_eq tower_modulus_positive ordinary_tower_discriminant_coprime_of_room)
open SpreadCodedHermitianNewton (pull_congr)
open SpreadCodedKroneckerDeterminant (isIntCell integerCells detDisc positive_scalarDet_gram)
open SpreadCodedLatticeGeometry (splitNeighborForm)
open SpreadCodedMatrixAlgebra
  (matAdd matScale matId canonicalCells canonical_of_self_adjoint same_refl rightMap_canonical
   matAdd_congr matScale_congr rightMap_id_left rightMap_add_left rightMap_add_right rightMap_scale_left
   subst_matScale)
open SpreadCodedShellBounds (natVal tower_lattice_inverse_pair_exact)
open SpreadCodedSplitNeighborDeterminant
  (conjugate_pair_pull scalarDet_of_same tower_lattice_self_adjoint)
open SpreadCodedTowerBoxes
  (positive_det_of_scaled_inv_pos positive_naturalPoint tower_lattice_diag_bound
   tower_lattice_inv_diag_bound)
open SpreadCodedTowerHenselSeed (towerLatticeInv)
open SpreadCodedTraceFamily
  (coded_commute_of_two_forms_general tower_commute_of_two_forms matZero omegaMat omegaMat_canonical
   omegaMat_quadratic codedRealify unrealify0 unrealify1 okPull0 okPull1 codedTraceForm
   codedTraceForm_canonical coded_trace_family_of_hermitian_isometry coded_cm_hermitian_of_trace_family
   tower_lattice_eq_codedTraceForm tower_cm_hermitian_of_trace_family)
open SpreadMatrixTrace (same chain flip pre post assoc)
open SpreadNeighborOrdinaryConductor (bases exponents tower_totient)
open SpreadNeighborTraceForm (pull compose subst_pull)
open SpreadOrthogonalProjector (adjoint subst_adjoint)


variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Adapted Trace Family and `𝒪_K`-Hermitian Isometry Equivalence -/

section AdaptedTraceFamily

def adaptedOmega (U V p k W c : PTm n) : PTm n :=
  matScale (ofGaussian oneCode c)
    (rightMap (adaptedSplitBasisInv V p k (two * W))
      (rightMap (omegaMat W) (adaptedSplitBasis U p k (two * W)) (two * W) (two * W) (two * W))
      (two * W) (two * W) (two * W))
    (two * W) (two * W)

def adaptedTracePartner (G U p k W : PTm n) : PTm n :=
  pull (rightMap G (omegaMat W) (two * W) (two * W) (two * W))
    (adaptedSplitBasis U p k (two * W)) (two * W)

ipra_subst adaptedOmega [subst_matScale, subst_rightMap, subst_adaptedSplitBasisInv,
  subst_adaptedSplitBasis, SpreadCodedTraceFamily.subst_omegaMat, subst_naturalPoint, PTm.subst_mul]
ipra_subst adaptedTracePartner [subst_pull, subst_rightMap, subst_adaptedSplitBasis,
  SpreadCodedTraceFamily.subst_omegaMat, PTm.subst_mul]

private theorem adaptedOmega_eq {U V p k W c : PTm n} :
    let N := two * W
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    Γ ⊢[PRAAx]
      same (rightMap BinvExact (rightMap (omegaMat W) B N N N) N N N) (adaptedOmega U V p k W c) N N :=
  rightMap_scale_left (ofGaussian oneCode c) (adaptedSplitBasisInv V p k (two * W))
    (rightMap (omegaMat W) (adaptedSplitBasis U p k (two * W)) (two * W) (two * W) (two * W))
    (two * W) (two * W) (two * W)

theorem adaptedOmega_quadratic {U V p c k W : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * W) (two * W) (two * W))
        (matScale (naturalPoint c) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W)) :
    let N := two * W
    let Ω' := adaptedOmega U V p k W c
    Γ ⊢[PRAAx]
      same (matAdd (rightMap Ω' Ω' N N N) (matScale (naturalPoint (num 2310)) (matId N) N N) N N) Ω' N N := by
  intro N Ω'
  let Ω := omegaMat W
  let B := adaptedSplitBasis U p k N
  let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
  have hBinvB := adaptedSplitBasis_inv_mul_exact (k := k) hp hc hVU
  have hBBinv := adaptedSplitBasis_mul_inv_exact (k := k) hp hc hVU
  have hOmEq : Γ ⊢[PRAAx] same Ω' (rightMap BinvExact (rightMap Ω B N N N) N N N) N N :=
    flip (adaptedOmega_eq (U := U) (V := V) (p := p) (k := k) (W := W) (c := c))
  have hSq : Γ ⊢[PRAAx]
      same (rightMap Ω' Ω' N N N) (rightMap BinvExact (rightMap (rightMap Ω Ω N N N) B N N N) N N N) N N :=
    by
      dsimp only [B, BinvExact, N] at hOmEq ⊢
      ipra_gauss_mat_mul [hOmEq, hBBinv]
  have hSc := flip (chain (GaussianMatrixTransport.scalar_between (naturalPoint (num 2310)) BinvExact B N N N)
    (matScale_congr (.eqRefl _) hBinvB))
  exact chain (matAdd_congr hSq hSc)
    (chain (flip (rightMap_add_right BinvExact
        (rightMap (rightMap Ω Ω N N N) B N N N)
        (rightMap (matScale (naturalPoint (num 2310)) (matId N) N N) B N N N) N N N))
      (chain (pre BinvExact N (flip (rightMap_add_left (rightMap Ω Ω N N N)
          (matScale (naturalPoint (num 2310)) (matId N) N N) B N N N)))
        (chain (pre BinvExact N (post B N (omegaMat_quadratic W)))
          (adaptedOmega_eq (U := U) (V := V) (p := p) (k := k) (W := W) (c := c)))))

theorem adaptedTracePartner_eq_rightMap {G U V p c k W : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * W) (two * W) (two * W))
        (matScale (naturalPoint c) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W)) :
    let N := two * W
    Γ ⊢[PRAAx]
      same (rightMap (adaptedSplitForm G U p k N) (adaptedOmega U V p k W c) N N N)
        (adaptedTracePartner G U p k W) N N := by
  intro N
  dsimp only [N, adaptedSplitForm, adaptedTracePartner, pull]
  ipra_gauss_mat_mul [
    flip (adaptedOmega_eq (Γ := Γ) (U := U) (V := V) (p := p) (k := k) (W := W) (c := c)),
    adaptedSplitBasis_mul_inv_exact (k := k) hp hc hVU]

theorem adapted_split_neighbor_to_base_cm_hermitian {H0 H1 H0' H1' A U X d p k W : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hH0 : Γ ⊢[PRAAx] canonicalCells H0 W W)
    (hH1 : Γ ⊢[PRAAx] canonicalCells H1 W W)
    (hAG : Γ ⊢[PRAAx]
      same (rightMap A (codedTraceForm H0 H1 W) (two * W) (two * W) (two * W))
        (matScale (naturalPoint d) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W))
    (hIso : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (codedTraceForm H0' H1' W) U p k (two * W)) X (two * W))
        (codedTraceForm H0 H1 W) (two * W) (two * W))
    (hIsoΩ : Γ ⊢[PRAAx]
      same (pull (adaptedTracePartner (codedTraceForm H0' H1' W) U p k W) X (two * W))
        (rightMap (codedTraceForm H0 H1 W) (omegaMat W) (two * W) (two * W) (two * W))
        (two * W) (two * W)) :
    let N := two * W
    let Y := rightMap (adaptedSplitBasis U p k N) X N N N
    let F0 := unrealify0 Y W
    let F1 := unrealify1 Y W
    Γ ⊢[PRAAx]
      same Y (codedRealify F0 F1 W) N N ⋏
      same (okPull0 H0' H1' F0 F1 W) H0 W W ⋏
      same (okPull1 H0' H1' F0 F1 W) H1 W W := by
  intro N Y F0 F1
  dsimp only [adaptedSplitForm] at hIso
  dsimp only [adaptedTracePartner] at hIsoΩ
  have hIsoY := chain (compose (codedTraceForm H0' H1' W) (adaptedSplitBasis U p k N) X N) hIso
  have hIsoYΩ := chain
    (compose (rightMap (codedTraceForm H0' H1' W) (omegaMat W) N N N) (adaptedSplitBasis U p k N) X N)
    hIsoΩ
  exact coded_cm_hermitian_of_trace_family hd hH0 hH1 (rightMap_canonical _ _ N N N) hAG hIsoY hIsoYΩ

theorem adapted_split_neighbor_automorphism_cm_hermitian {H0 H1 A U V X d p c k W : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hH0 : Γ ⊢[PRAAx] canonicalCells H0 W W)
    (hH1 : Γ ⊢[PRAAx] canonicalCells H1 W W)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * W) (two * W) (two * W))
        (matScale (naturalPoint c) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W))
    (hAG : Γ ⊢[PRAAx]
      same (rightMap A (codedTraceForm H0 H1 W) (two * W) (two * W) (two * W))
        (matScale (naturalPoint d) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W))
    (hAuto : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (codedTraceForm H0 H1 W) U p k (two * W)) X (two * W))
        (adaptedSplitForm (codedTraceForm H0 H1 W) U p k (two * W)) (two * W) (two * W))
    (hAutoΩ : Γ ⊢[PRAAx]
      same (pull (adaptedTracePartner (codedTraceForm H0 H1 W) U p k W) X (two * W))
        (adaptedTracePartner (codedTraceForm H0 H1 W) U p k W) (two * W) (two * W)) :
    let N := two * W
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    let Z := rightMap (rightMap B X N N N) BinvExact N N N
    let F0 := unrealify0 Z W
    let F1 := unrealify1 Z W
    let Ω' := adaptedOmega U V p k W c
    Γ ⊢[PRAAx]
      same (rightMap X Ω' N N N) (rightMap Ω' X N N N) N N ⋏
      same Z (codedRealify F0 F1 W) N N ⋏
      same (okPull0 H0 H1 F0 F1 W) H0 W W ⋏
      same (okPull1 H0 H1 F0 F1 W) H1 W W := by
  intro N B BinvExact Z F0 F1 Ω'
  let G := codedTraceForm H0 H1 W
  let Ω := omegaMat W
  dsimp only [adaptedSplitForm] at hAuto
  dsimp only [adaptedTracePartner] at hAutoΩ
  have hBinvB := adaptedSplitBasis_inv_mul_exact (k := k) hp hc hVU
  have hBBinv := adaptedSplitBasis_mul_inv_exact (k := k) hp hc hVU
  have hIsoZ := conjugate_pair_pull (codedTraceForm_canonical H0 H1 W) hBBinv hAuto
  have hIsoZΩ := conjugate_pair_pull (rightMap_canonical G Ω N N N) hBBinv hAutoΩ
  have hCommZ := coded_commute_of_two_forms_general hd (rightMap_canonical _ _ N N N)
    (omegaMat_canonical W) hAG hIsoZ hIsoZΩ
  have hCommX := GaussianMatrixTransport.commute_of_split
    (flip (adaptedOmega_eq (U := U) (V := V) (p := p) (k := k) (W := W) (c := c)))
    hBinvB (same_refl Z N N) hCommZ
  have hCM := coded_cm_hermitian_of_trace_family hd hH0 hH1 (rightMap_canonical _ _ N N N) hAG hIsoZ hIsoZΩ
  exact .andI hCommX hCM

theorem adapted_split_neighbor_automorphism_of_cm_hermitian {H0 H1 F0 F1 U V p c k W : PTm n}
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * W) (two * W) (two * W))
        (matScale (naturalPoint c) (matId (two * W)) (two * W) (two * W)) (two * W) (two * W))
    (hF0 : Γ ⊢[PRAAx] canonicalCells F0 W W)
    (hF1 : Γ ⊢[PRAAx] canonicalCells F1 W W)
    (h0 : Γ ⊢[PRAAx] same (okPull0 H0 H1 F0 F1 W) H0 W W)
    (h1 : Γ ⊢[PRAAx] same (okPull1 H0 H1 F0 F1 W) H1 W W) :
    let N := two * W
    let G := codedTraceForm H0 H1 W
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    let X := rightMap BinvExact (rightMap (codedRealify F0 F1 W) B N N N) N N N
    Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm G U p k N) X N) (adaptedSplitForm G U p k N) N N ⋏
      same (pull (adaptedTracePartner G U p k W) X N) (adaptedTracePartner G U p k W) N N := by
  intro N G B BinvExact X
  let R := codedRealify F0 F1 W
  have hBX : Γ ⊢[PRAAx] same (rightMap B X N N N) (rightMap R B N N N) N N := by
    have hBBinv := adaptedSplitBasis_mul_inv_exact (k := k) hp hc hVU
    exact chain (flip (assoc B BinvExact (rightMap R B N N N) N N N N))
      (chain (post (rightMap R B N N N) N hBBinv)
        (rightMap_id_left (rightMap R B N N N) N N (rightMap_canonical R B N N N)))
  have hFam := coded_trace_family_of_hermitian_isometry (H0' := H0) (H1' := H1) hF0 hF1 h0 h1
  dsimp only [adaptedSplitForm, adaptedTracePartner]
  have hG' := chain (flip (compose G B X N))
    (chain (pull_congr (same_refl G N N) hBX)
      (chain (compose G R B N) (pull_congr hFam.andE₁ (same_refl B N N))))
  let GΩ := rightMap G (omegaMat W) N N N
  have hG'Ω := chain (flip (compose GΩ B X N))
    (chain (pull_congr (same_refl GΩ N N) hBX)
      (chain (compose GΩ R B N) (pull_congr hFam.andE₂ (same_refl B N N))))
  exact .andI hG' hG'Ω

end AdaptedTraceFamily

/-! ## Tower Adapted Split Neighbors and Conductor Cancellation -/

section TowerAdaptedNeighbor

theorem tower_lattice_det_positive (s e : PTm n) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    Γ ⊢[PRAAx] positive (scalarDet (towerLattice s e) N) := by
  intro q N
  let x0 := pairT s e
  have hMod := tower_modulus_eq (Γ := Γ) s e
  have hQ := tower_modulus_positive (Γ := Γ) s e
  have hb : Γ ⊢[PRAAx] le one (succ two * iterModulus bases (exponents towerAlpha towerBeta) (num 5) x0) :=
    Common.one_le_mul _ _ (by ipra_le!) (le_congr (.eqRefl one) hMod.eqSymm hQ)
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  have hPosA : Γ ⊢[PRAAx] positive (scalarDet (towerLatticeInv s e) N) :=
    positive_congr (scalarDet_of_same _ _ N hEx.andE₂.andE₂.andE₂.andE₂.andE₁).eqSymm
      (positive_scalarDet_gram _ _ N hb)
  exact positive_det_of_scaled_inv_pos hEx.andE₁ hPosA hEx.andE₂.andE₂.andE₂.andE₂.andE₂

theorem tower_adapted_neighbor_package (s e U V p c k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hUint : Γ ⊢[PRAAx] integerCells U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hForm : Γ ⊢[PRAAx]
      splitNeighborForm p k (pull (towerLattice s e) U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let N := two * phi q
    let d := num 9239 * q
    let K := towerLattice s e
    let A := towerLatticeInv s e
    let G' := adaptedSplitForm K U p k N
    let A' := adaptedSplitInv A V p k N
    Γ ⊢[PRAAx]
      integerCells G' N ⋏
      same (adjoint G' N N) G' N N ⋏
      same (rightMap A' G' N N N) (matScale (naturalPoint (c * c * d)) (matId N) N N) N N ⋏
      neg (scalarDet G' N ≐ qzero) := by
  intro q N d K A G' A'
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) hp.andE₁
  have hIntG' := adaptedSplitForm_integerCells hp hEx.andE₂.andE₁ hUint hForm
  have hInv := adapted_split_neighbor_gram_inv (d := d) (k := k) hp1 hc hVU
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₂
  have hDetNz := adapted_split_neighbor_det_nonzero (k := k) hEx.andE₁ hp1 hc hVU
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI hIntG' (.andI hInv.andE₁ (.andI hInv.andE₂.andE₂ hDetNz))

theorem tower_adapted_neighbor_discriminant_coprime (s e U V p c k r : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] le (k + k) (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hr : Γ ⊢[PRAAx] prime r)
    (hRoom : Γ ⊢[PRAAx] le (succ (num 4 * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) r)
    (hCopC : Γ ⊢[PRAAx] neg (rem c r ≐ zero))
    (hUint : Γ ⊢[PRAAx] integerCells U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hVint : Γ ⊢[PRAAx] integerCells V (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let N := two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    Γ ⊢[PRAAx] neg (rem (detDisc (adaptedSplitForm (towerLattice s e) U p k N) N) r ≐ zero) := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact adapted_split_neighbor_discriminant_coprime hp hk hr hEx.andE₂.andE₁ hUint hVint hVU
    (tower_lattice_det_positive s e) (ordinary_tower_discriminant_coprime_of_room s e r hr hRoom) hCopC

theorem tower_adapted_neighbor_definite (s e U V X p c k M i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx]
      cell (rightMap (adjoint X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        (rightMap (adaptedSplitForm (towerLattice s e) U p k
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M)
        M (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))) M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact adapted_split_neighbor_definite hEx.andE₁ hp hc hVU
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hXcan hi hj hZero

theorem tower_adapted_neighbor_automorphism_det_norm_one (s e U V X p c k : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAuto : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let N := two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    Γ ⊢[PRAAx] qmul (point (scalarDet X N)) (scalarDet X N) ≐ qone := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  exact adapted_split_neighbor_automorphism_det_norm_one hEx.andE₁ hp hc hVU
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hAuto

theorem tower_adapted_neighbor_cm_hermitian_of_trace_family (s e U X p k : PTm n)
    (hIso : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (towerLattice s e)
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIsoΩ : Γ ⊢[PRAAx]
      same (pull (adaptedTracePartner (towerLattice s e) U p k
          (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (rightMap (towerLattice s e)
          (omegaMat (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let W := phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    let N := two * W
    let C := ordinaryCycForm towerAlpha towerBeta (pairT s e)
    let Y := rightMap (adaptedSplitBasis U p k N) X N N N
    let F0 := unrealify0 Y W
    let F1 := unrealify1 Y W
    Γ ⊢[PRAAx]
      same Y (codedRealify F0 F1 W) N N ⋏
      same (okPull0 C (matZero W W) F0 F1 W) C W W ⋏
      same (okPull1 C (matZero W W) F0 F1 W) (matZero W W) W W := by
  intro W N C Y F0 F1
  dsimp only [adaptedSplitForm] at hIso
  dsimp only [adaptedTracePartner] at hIsoΩ
  have hKEq := tower_lattice_eq_codedTraceForm (Γ := Γ) s e
  have hIsoY := chain (pull_congr (flip hKEq) (same_refl Y N N))
    (chain (compose (towerLattice s e) (adaptedSplitBasis U p k N) X N) hIso)
  have hIsoYΩ := chain (pull_congr (post (omegaMat W) N (flip hKEq)) (same_refl Y N N))
    (chain (compose (rightMap (towerLattice s e) (omegaMat W) N N N)
      (adaptedSplitBasis U p k N) X N) hIsoΩ)
  exact tower_cm_hermitian_of_trace_family s e C (matZero W W) Y
    (rightMap_canonical _ _ N N N) hIsoY hIsoYΩ

theorem tower_adapted_neighbor_automorphism_cm_hermitian (s e U V X p c k : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAuto : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hAutoΩ : Γ ⊢[PRAAx]
      same (pull (adaptedTracePartner (towerLattice s e) U p k
          (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (adaptedTracePartner (towerLattice s e) U p k
          (phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let W := phi (num 18480 * (num 3 * pw (num 3) e * pw two s))
    let N := two * W
    let C := ordinaryCycForm towerAlpha towerBeta (pairT s e)
    let B := adaptedSplitBasis U p k N
    let BinvExact := matScale (ofGaussian oneCode c) (adaptedSplitBasisInv V p k N) N N
    let Z := rightMap (rightMap B X N N N) BinvExact N N N
    let F0 := unrealify0 Z W
    let F1 := unrealify1 Z W
    let Ω' := adaptedOmega U V p k W c
    Γ ⊢[PRAAx]
      same (rightMap X Ω' N N N) (rightMap Ω' X N N N) N N ⋏
      same Z (codedRealify F0 F1 W) N N ⋏
      same (okPull0 C (matZero W W) F0 F1 W) C W W ⋏
      same (okPull1 C (matZero W W) F0 F1 W) (matZero W W) W W := by
  intro W N C B BinvExact Z F0 F1 Ω'
  let K := towerLattice s e
  dsimp only [adaptedSplitForm] at hAuto
  dsimp only [adaptedTracePartner] at hAutoΩ
  have hKcan := canonical_of_self_adjoint (tower_lattice_self_adjoint (Γ := Γ) s e)
  have hBinvB := adaptedSplitBasis_inv_mul_exact (k := k) hp hc hVU
  have hBBinv := adaptedSplitBasis_mul_inv_exact (k := k) hp hc hVU
  have hIsoZ := conjugate_pair_pull hKcan hBBinv hAuto
  have hIsoZΩ := conjugate_pair_pull (rightMap_canonical K (omegaMat W) N N N) hBBinv hAutoΩ
  have hCommZ := tower_commute_of_two_forms s e K Z (omegaMat W)
    (rightMap_canonical _ _ N N N) (omegaMat_canonical W) hIsoZ hIsoZΩ
  have hCommX := GaussianMatrixTransport.commute_of_split
    (flip (adaptedOmega_eq (U := U) (V := V) (p := p) (k := k) (W := W) (c := c)))
    hBinvB (same_refl Z N N) hCommZ
  have hKEq := tower_lattice_eq_codedTraceForm (Γ := Γ) s e
  have hCM := tower_cm_hermitian_of_trace_family s e C (matZero W W) Z
    (rightMap_canonical _ _ N N N)
    (chain (pull_congr (flip hKEq) (same_refl Z N N)) hIsoZ)
    (chain (pull_congr (post (omegaMat W) N (flip hKEq)) (same_refl Z N N)) hIsoZΩ)
  exact .andI hCommX hCM

theorem tower_to_adapted_neighbor_integer_box_raw (s e U X B_H p k i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hIso : Γ ⊢[PRAAx]
      same (pull (towerLattice s e) X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (adaptedSplitForm (towerLattice s e) U p k (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hDiagH : Γ ⊢[PRAAx]
      cell (pull (towerLattice s e) U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j ≐
        naturalPoint (natVal (cell (pull (towerLattice s e) U
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j)))
    (hCapH : Γ ⊢[PRAAx]
      le (natVal (cell (pull (towerLattice s e) U
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j)) B_H) :
    let q := num 18480 * (num 3 * pw (num 3) e * pw two s)
    let a := zabs (numeratorOf (fstT (cell X i j)))
    Γ ⊢[PRAAx] le (num 9239 * q * (a * a)) (num 147840 * (p * p * B_H)) := by
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  have hABnd := tower_lattice_inv_diag_bound s e i hi
  exact base_to_adapted_integer_box hEx.andE₁ hp hXcan hIntX
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hIso hi hj
    (positive_congr hABnd.andE₁.eqSymm (positive_naturalPoint _))
    hABnd.andE₂.andE₁ hDiagH hCapH

theorem tower_to_adapted_neighbor_integer_box (s e U X B_H p k i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hIso : Γ ⊢[PRAAx]
      same (pull (towerLattice s e) X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (adaptedSplitForm (towerLattice s e) U p k (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hDiagH : Γ ⊢[PRAAx]
      cell (pull (towerLattice s e) U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j ≐
        naturalPoint (natVal (cell (pull (towerLattice s e) U
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j)))
    (hCapH : Γ ⊢[PRAAx]
      le (natVal (cell (pull (towerLattice s e) U
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) j j))
        (B_H * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) :
    let a := zabs (numeratorOf (fstT (cell X i j)))
    Γ ⊢[PRAAx] le (num 9239 * (a * a)) (num 30720 * (p * p * B_H)) := by
  let M := num 3 * pw (num 3) e * pw two s
  let q := num 18480 * M
  let a := zabs (numeratorOf (fstT (cell X i j)))
  have hQ : Γ ⊢[PRAAx] le one q := tower_modulus_positive s e
  have hPhi : Γ ⊢[PRAAx] phi q ≐ num 3840 * M := tower_totient s e
  have hRaw := tower_to_adapted_neighbor_integer_box_raw s e U X (B_H * phi q) p k i j
    hp hXcan hIntX hIso hi hj hDiagH hCapH
  have hLHS : Γ ⊢[PRAAx] num 9239 * q * (a * a) ≐ q * (num 9239 * (a * a)) := by ipra_ring
  have hRHS1 : Γ ⊢[PRAAx]
      num 147840 * (p * p * (B_H * phi q)) ≐ num 147840 * (p * p * (B_H * (num 3840 * M))) :=
    congrMul (.eqRefl (num 147840)) (congrMul (.eqRefl (p * p)) (congrMul (.eqRefl B_H) hPhi))
  have hRHS2 : Γ ⊢[PRAAx]
      num 147840 * (p * p * (B_H * (num 3840 * M))) ≐ q * (num 30720 * (p * p * B_H)) := by
    dsimp only [q, M]
    ipra_ring
  exact Common.mul_cancel_le hQ (le_congr hLHS (hRHS1.eqTrans hRHS2) hRaw)

theorem adapted_neighbor_to_tower_integer_box (s e U V X B_AU p c k i j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] le one c)
    (hVU : Γ ⊢[PRAAx]
      same (rightMap V U (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (matScale (naturalPoint c) (matId (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hXcan : Γ ⊢[PRAAx] canonicalCells X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
      (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hIntX : Γ ⊢[PRAAx] isIntCell (cell X i j))
    (hIso : Γ ⊢[PRAAx]
      same (pull (adaptedSplitForm (towerLattice s e) U p k
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        X (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
        (towerLattice s e)
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
        (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hi : Γ ⊢[PRAAx] lt i (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hj : Γ ⊢[PRAAx] lt j (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
    (hDiagAU : Γ ⊢[PRAAx]
      cell (pull (towerLatticeInv s e)
          (adjoint V (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) i i ≐
        naturalPoint (natVal (cell (pull (towerLatticeInv s e)
          (adjoint V (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) i i)))
    (hCapAU : Γ ⊢[PRAAx]
      le (natVal (cell (pull (towerLatticeInv s e)
          (adjoint V (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))
            (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s))))
          (two * phi (num 18480 * (num 3 * pw (num 3) e * pw two s)))) i i)) B_AU) :
    let a := zabs (numeratorOf (fstT (cell X i j)))
    Γ ⊢[PRAAx] le (c * c * num 9239 * (a * a)) (num 960 * (p * p * B_AU)) := by
  let M := num 3 * pw (num 3) e * pw two s
  let q := num 18480 * M
  let a := zabs (numeratorOf (fstT (cell X i j)))
  have hEx := tower_lattice_inverse_pair_exact (Γ := Γ) s e
  have hKBnd := tower_lattice_diag_bound s e j hj
  have hRaw := adapted_to_base_integer_box hEx.andE₁ hp hc hVU
    hEx.andE₂.andE₂.andE₂.andE₁ hEx.andE₂.andE₂.andE₂.andE₂.andE₁
    hEx.andE₂.andE₂.andE₂.andE₂.andE₂ hXcan hIntX hIso hi hj hDiagAU hCapAU hKBnd.andE₂.andE₁
  have hQ : Γ ⊢[PRAAx] le one q := tower_modulus_positive s e
  have hPhi : Γ ⊢[PRAAx] phi q ≐ num 3840 * M := tower_totient s e
  have hLHS : Γ ⊢[PRAAx] c * c * (num 9239 * q) * (a * a) ≐ q * (c * c * num 9239 * (a * a)) := by
    ipra_ring
  have hRHS1 : Γ ⊢[PRAAx]
      (p * p * B_AU) * (num 4620 * phi q) ≐ (p * p * B_AU) * (num 4620 * (num 3840 * M)) :=
    congrMul (.eqRefl (p * p * B_AU)) (congrMul (.eqRefl (num 4620)) hPhi)
  have hRHS2 : Γ ⊢[PRAAx]
      (p * p * B_AU) * (num 4620 * (num 3840 * M)) ≐ q * (num 960 * (p * p * B_AU)) := by
    dsimp only [q, M]
    ipra_ring
  exact Common.mul_cancel_le hQ (le_congr hLHS (hRHS1.eqTrans hRHS2) hRaw)

end TowerAdaptedNeighbor

#print axioms adaptedOmega_quadratic
#print axioms adaptedTracePartner_eq_rightMap
#print axioms adapted_split_neighbor_to_base_cm_hermitian
#print axioms adapted_split_neighbor_automorphism_cm_hermitian
#print axioms tower_adapted_neighbor_package
#print axioms tower_adapted_neighbor_discriminant_coprime
#print axioms tower_adapted_neighbor_cm_hermitian_of_trace_family
#print axioms tower_adapted_neighbor_automorphism_cm_hermitian
#print axioms tower_to_adapted_neighbor_integer_box
#print axioms adapted_neighbor_to_tower_integer_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedAdaptedNeighbor
