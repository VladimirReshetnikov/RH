import IPRADerivations.Algebra.FiniteSeries.TowerFourierWordRead
import IPRADerivations.Algebra.FiniteSeries.CopyConstant
import IPRADerivations.Algebra.FiniteSeries.TowerPrescribedPoly

/-! # Copied-Coordinate Tower Fourier Resolution and Word Read

Lifts the residue Fourier resolution, cyclotomic source lift, and normalized
word-reading theorems from a single block of `H` Gram rows over `Q` sites
to `copies` replicated blocks (`copies * H` rows over `Q * copies` sites)
with `copyMatrix p G Q H copies M`, constant weights `constantWeights (copies * H) w_mult`,
and copied blockwise permutation routes `copiedRouteTable copies Q r T_maps`.

Main results:
1. **Section 1 (`CopiedRoutes`)**: `copiedRouteMap` and `copiedRouteTable` send
   site `u = copies * h + c` (`h = quo u copies`, `c = rem u copies`) to
   `copies * T_i(h) + c`, preserving bijectivity (`copied_site_map`, `copied_routes`).
2. **Section 2 (`CopiedFourierResolution`)**: `tower_copied_fourier_resolution`,
   `tower_copied_cyclotomic_fourier_resolution`, `monic_word_seq_copied_cyclotomic_resolution`,
   and the unconditional `p = 3, H = 5` instance `four_site_copied_fourier_resolution_p3_H5`.
3. **Section 3 (`CopiedWordRead`)**: `tower_copied_weighted_source_lift`,
   `tower_copied_weighted_source_lift_scalar`, `tower_copied_cyclotomic_weighted_source_lift`,
   `tower_copied_cyclotomic_weighted_source_lift_scalar`, `tower_copied_normalized_read_target`,
   `tower_copied_normalized_read_of_retract`, and `tower_copied_unit_adjust_normalized_read`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.PermutationTables
  (siteMap subst_siteMap sitePermutation subst_sitePermutation routes subst_routes route_at site_map_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
  (labels distinct_labels forwardTable inverseTable partner_permutations partner_labels)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiTwo (three four prime_three)
open LeanProofs.IPRA.Foundations.OppositeResidues (oppositeTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
  (basis subst_basis generatorRelation subst_generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Combinatorics.LegendreFact (pw_dvd_pw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans')

/-! ## Section 1: Copied Route Permutations -/

section CopiedRoutes

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Route map body on `Q * copies` indices: sends `u` to `copies * T_i (quo u copies) + rem u copies`. -/
def copiedRouteBody : PTm 2 :=
  let copies := fstT (var 1)
  let T_i := sndT (var 1)
  copies * entry T_i (quo (var 0) copies) + rem (var 0) copies

/-- Permutation on `Q * copies` sites replicating `T_i` on each copy block. -/
def copiedRouteMap (copies Q T_i : PTm n) : PTm n :=
  sequence copiedRouteBody (Q * copies) (pairT copies T_i)
ipra_subst copiedRouteMap [subst_sequence]

/-- Table body building `copiedRouteMap` row-by-row from `T_maps`. -/
def copiedRouteTableBody : PTm 2 :=
  let copies := fstT (fstT (var 1))
  let Q := sndT (fstT (var 1))
  let T_maps := sndT (var 1)
  copiedRouteMap copies Q (entry T_maps (var 0))

/-- Length-`r` route table of copied permutations over `Q * copies` sites. -/
def copiedRouteTable (copies Q r T_maps : PTm n) : PTm n :=
  sequence copiedRouteTableBody r (pairT (pairT copies Q) T_maps)
ipra_subst copiedRouteTable [subst_sequence, subst_copiedRouteMap]

theorem copied_route_map_at (copies Q T_i u : PTm n) (hu : Γ ⊢[PRAAx] lt u (Q * copies)) :
    Γ ⊢[PRAAx] entry (copiedRouteMap copies Q T_i) u ≐
      copies * entry T_i (quo u copies) + rem u copies := by
  refine (sequence_decode copiedRouteBody hu).eqTrans ?_
  ipra_eval [copiedRouteBody, PTm.subst_add, PTm.subst_mul, subst_entry, quo, rem]

theorem copied_route_table_at (copies Q r T_maps i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] entry (copiedRouteTable copies Q r T_maps) i ≐
      copiedRouteMap copies Q (entry T_maps i) := by
  refine (sequence_decode copiedRouteTableBody hi).eqTrans ?_
  ipra_eval [copiedRouteTableBody, subst_copiedRouteMap, subst_entry]

private theorem pos_of_lt_mul_right {Q copies u : PTm n}
    (hu : Γ ⊢[PRAAx] lt u (Q * copies)) : Γ ⊢[PRAAx] copies ≐ succ (pred copies) := by
  refine .orE (zero_or_succ copies) ?_ Prf.hyp0
  have hzero : ((copies ≐ zero) :: Γ) ⊢[PRAAx] Q * copies ≐ zero :=
    (congrMul (.eqRefl Q) Prf.hyp0).eqTrans (mul_zero Q)
  exact lt_zero_absurd _ (lt_congr (.eqRefl u) hzero hu.wk)

theorem copied_route_map_spec (copies Q T_i u : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (Q * copies))
    (hT : Γ ⊢[PRAAx] lt (entry T_i (quo u copies)) Q) :
    Γ ⊢[PRAAx] lt (entry (copiedRouteMap copies Q T_i) u) (Q * copies) ⋏
      quo (entry (copiedRouteMap copies Q T_i) u) copies ≐ entry T_i (quo u copies) ⋏
      rem (entry (copiedRouteMap copies Q T_i) u) copies ≐ rem u copies := by
  have hpos := pos_of_lt_mul_right hu
  have hrem := (div_mod_at (x := u) hpos).andE₂
  have hidx := copy_index Q copies (entry T_i (quo u copies)) (rem u copies) hT hrem
  have hat := copied_route_map_at copies Q T_i u hu
  refine .andI
    (lt_congr hat.eqSymm (mul_comm Q copies).eqSymm hidx.andE₁)
    (.andI
      ((congrAp2 quoF hat (.eqRefl copies)).eqTrans hidx.andE₂.andE₁)
      ((congrAp2 remF hat (.eqRefl copies)).eqTrans hidx.andE₂.andE₂))

theorem copied_site_map (copies Q T_i B_i : PTm n)
    (hTB : Γ ⊢[PRAAx] siteMap T_i B_i Q) :
    Γ ⊢[PRAAx] siteMap (copiedRouteMap copies Q T_i) (copiedRouteMap copies Q B_i) (Q * copies) := by
  ipra_enter [hu] with [hTB] using [subst_siteMap, subst_copiedRouteMap]
  let u : PTm (n + 1) := var 0
  let copies' := Syn.shift copies
  let Q' := Syn.shift Q
  let T_i' := Syn.shift T_i
  let B_i' := Syn.shift B_i
  have hpos : (lt u (Q' * copies') :: Γ.map Fm.shift) ⊢[PRAAx] copies' ≐ succ (pred copies') :=
    pos_of_lt_mul_right hu
  have hu' : (lt u (Q' * copies') :: Γ.map Fm.shift) ⊢[PRAAx] lt u (copies' * Q') :=
    lt_congr (.eqRefl u) (mul_comm Q' copies') hu
  have hquo_lt : (lt u (Q' * copies') :: Γ.map Fm.shift) ⊢[PRAAx] lt (quo u copies') Q' :=
    Division.quo_lt_of_lt_mul hpos hu'
  have hmap := site_map_at T_i' B_i' Q' (quo u copies') hTB hquo_lt
  have hspec := copied_route_map_spec copies' Q' T_i' u hu hmap.andE₁
  let y := entry (copiedRouteMap copies' Q' T_i') u
  have hbat := copied_route_map_at copies' Q' B_i' y hspec.andE₁
  have hB : (lt u (Q' * copies') :: Γ.map Fm.shift) ⊢[PRAAx]
      entry (copiedRouteMap copies' Q' B_i') y ≐ u :=
    hbat.eqTrans
      ((congrAdd (congrMul (.eqRefl copies') ((entry_congr (.eqRefl B_i') hspec.andE₂.andE₁).eqTrans hmap.andE₂))
        hspec.andE₂.andE₂).eqTrans (div_mod_at (x := u) hpos).andE₁.eqSymm)
  exact .andI hspec.andE₁ hB

theorem copied_routes (copies Q r T_maps B_maps : PTm n)
    (perm : Γ ⊢[PRAAx] routes T_maps B_maps Q r) :
    Γ ⊢[PRAAx] routes (copiedRouteTable copies Q r T_maps) (copiedRouteTable copies Q r B_maps) (Q * copies) r := by
  ipra_enter [hi] with [perm] using [subst_routes, subst_sitePermutation, subst_copiedRouteTable, subst_entry]
  have hperm_i := route_at _ _ _ _ _ perm hi
  have hT_eq := copied_route_table_at (Syn.shift copies) (Syn.shift Q) (Syn.shift r) (Syn.shift T_maps) (var 0) hi
  have hB_eq := copied_route_table_at (Syn.shift copies) (Syn.shift Q) (Syn.shift r) (Syn.shift B_maps) (var 0) hi
  have hsm1 := copied_site_map (Syn.shift copies) (Syn.shift Q)
    (entry (Syn.shift T_maps) (var 0)) (entry (Syn.shift B_maps) (var 0)) hperm_i.andE₁
  have hsm2 := copied_site_map (Syn.shift copies) (Syn.shift Q)
    (entry (Syn.shift B_maps) (var 0)) (entry (Syn.shift T_maps) (var 0)) hperm_i.andE₂
  exact .andI
    (by ipra_rw [hT_eq, hB_eq] using [subst_siteMap]; exact hsm1)
    (by ipra_rw [hT_eq, hB_eq] using [subst_siteMap]; exact hsm2)

end CopiedRoutes

/-! ## Section 2: Copied-Matrix Tower Fourier Resolution -/

section CopiedFourierResolution

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem one_le_num5_cf : Γ ⊢[PRAAx] le one (num 5 : PTm n) :=
  le_trans Common.one_le_two (le_trans (le_succ_self two) (le_trans (le_succ_self three) (le_succ_self four)))

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem dvd_3_5_cf : Γ ⊢[PRAAx] neg (dvd three (num 5 : PTm n)) := by
  refine .impI ?_
  have hd : ((dvd three (num 5 : PTm n)) :: Γ) ⊢[PRAAx] rem (num 5) three ≐ zero := Prf.hyp0
  have hp3 : ((dvd three (num 5 : PTm n)) :: Γ) ⊢[PRAAx] (three : PTm n) ≐ succ two := .eqRefl _
  have h5 : ((dvd three (num 5 : PTm n)) :: Γ) ⊢[PRAAx] (num 5 : PTm n) ≐ three * one + two := by
    apply deriveNat; ipra_simps; norm_num
  have hr2 : ((dvd three (num 5 : PTm n)) :: Γ) ⊢[PRAAx] rem (num 5) three ≐ two :=
    (div_mod_unique_at hp3 h5 (le_refl three)).andE₂
  exact succ_ne_zero' _ (hr2.eqSymm.eqTrans hd)

omit [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem norm_p3_H5_cf : Γ ⊢[PRAAx] rem ((num 5 : PTm n) * two * (one * one)) three ≐ one := by
  have hp3 : Γ ⊢[PRAAx] (three : PTm n) ≐ succ two := .eqRefl _
  have heq : Γ ⊢[PRAAx] (num 5 : PTm n) * two * (one * one) ≐ three * three + one := by
    apply deriveNat; ipra_simps; norm_num
  exact (div_mod_unique_at hp3 heq (le_succ_self two)).andE₂

omit [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] in
private theorem copied_gram_family_of_dual_and_partners
    (p G rI T Q H copies M Y E_gaps T_maps B_maps r w_mult : PTm n)
    (posp : Γ ⊢[PRAAx] le one p)
    (perm : Γ ⊢[PRAAx] routes T_maps B_maps Q r)
    (hdual : Γ ⊢[PRAAx] dualFrame p G rI T Q M Y (constantWeights H w_mult) H)
    (hcp : Γ ⊢[PRAAx] columnPartnerFamily p G rI T Q M Y H E_gaps T_maps r) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (Q * copies))) ⟶
        gramRow (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G)) (Syn.shift (Syn.shift rI))
          (Syn.shift (Syn.shift T)) (Syn.shift (Syn.shift (Q * copies)))
          (Syn.shift (Syn.shift (copyMatrix p G Q H copies M)))
          (Syn.shift (Syn.shift (constantWeights (copies * H) w_mult)))
          (entry (Syn.shift (Syn.shift E_gaps)) (var 1))
          (Syn.shift (Syn.shift (copies * H))) (var 0)
          (entry (entry (Syn.shift (Syn.shift (copiedRouteTable copies Q r T_maps))) (var 1)) (var 0)))) := by
  ipra_enter [hi, hu] with [posp, perm, hdual, hcp]
    using [subst_gramRow, subst_entry, subst_copyMatrix, subst_copiedRouteTable, subst_constantWeights,
      subst_dualFrame, subst_columnPartnerFamily, PTm.subst_mul]
  let c' := Syn.shift (Syn.shift copies)
  let Q' := Syn.shift (Syn.shift Q)
  let H' := Syn.shift (Syn.shift H)
  let T_maps' := Syn.shift (Syn.shift T_maps)
  let B_maps' := Syn.shift (Syn.shift B_maps)
  let r' := Syn.shift (Syn.shift r)
  have hpos : _ ⊢[PRAAx] c' ≐ succ (pred c') := pos_of_lt_mul_right hu
  have hu_mul : _ ⊢[PRAAx] lt (var 0) (c' * Q') := lt_congr (.eqRefl _) (mul_comm Q' c') hu
  have hq_lt : _ ⊢[PRAAx] lt (quo (var 0) c') Q' := Division.quo_lt_of_lt_mul hpos hu_mul
  have hperm_i := route_at T_maps' B_maps' Q' r' (var 1) perm hi
  have hs := site_map_at _ _ _ _ hperm_i.andE₁ hq_lt
  have hspec := copied_route_map_spec c' Q' (entry T_maps' (var 1)) (var 0) hu hs.andE₁
  have htab := copied_route_table_at c' Q' r' T_maps' (var 1) hi
  have hj : _ ⊢[PRAAx] lt (entry (entry (copiedRouteTable c' Q' r' T_maps') (var 1)) (var 0)) (Q' * c') :=
    lt_congr (entry_congr htab (.eqRefl _)).eqSymm (.eqRefl _) hspec.andE₁
  have hq : _ ⊢[PRAAx] quo (entry (entry (copiedRouteTable c' Q' r' T_maps') (var 1)) (var 0)) c' ≐
      entry (entry T_maps' (var 1)) (quo (var 0) c') :=
    (congrAp2 quoF (entry_congr htab (.eqRefl _)) (.eqRefl c')).eqTrans hspec.andE₂.andE₁
  have hr : _ ⊢[PRAAx] rem (entry (entry (copiedRouteTable c' Q' r' T_maps') (var 1)) (var 0)) c' ≐
      rem (var 0) c' :=
    (congrAp2 remF (entry_congr htab (.eqRefl _)) (.eqRefl c')).eqTrans hspec.andE₂.andE₂
  have col_i : (lt (var 0) (Q' * c') :: lt (var 1) r' :: List.map (Fm.shift ∘ Fm.shift) Γ) ⊢[PRAAx]
      columnPartners (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G))
        (Syn.shift (Syn.shift rI)) (Syn.shift (Syn.shift T)) Q'
        (Syn.shift (Syn.shift M)) (Syn.shift (Syn.shift Y))
        (entry (Syn.shift (Syn.shift E_gaps)) (var 1)) H' (entry T_maps' (var 1)) := by
    unfold columnPartnerFamily at hcp
    dsimp only [Q', c', r', T_maps', H', Syn.shift]
    ipra_elim hcp at (var 1) with [hi] using [subst_columnPartners, subst_entry]
  have hgram : (lt (var 0) (Q' * c') :: lt (var 1) r' :: List.map (Fm.shift ∘ Fm.shift) Γ) ⊢[PRAAx]
      gramRow (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G))
        (Syn.shift (Syn.shift rI)) (Syn.shift (Syn.shift T)) (Q' * c')
        (copyMatrix (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift G)) Q' H' c' (Syn.shift (Syn.shift M)))
        (copyWeights H' c' (constantWeights H' (Syn.shift (Syn.shift w_mult))))
        (entry (Syn.shift (Syn.shift E_gaps)) (var 1)) (c' * H') (var 0)
        (entry (entry (copiedRouteTable c' Q' r' T_maps') (var 1)) (var 0)) :=
    gram_row_of_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ posp hu hj hq hr hdual col_i
  have hw := copy_constant_weights_eq
    (Γ := lt (var 0) (Q' * c') :: lt (var 1) r' :: List.map (Fm.shift ∘ Fm.shift) Γ)
    H' c' (Syn.shift (Syn.shift w_mult))
  dsimp only [Q', c', r', T_maps', H', Syn.shift] at hw
  ipra_rw [hw.eqSymm] using [subst_gramRow]
  exact hgram

/-- Copied-matrix contraction of `gapFamily` into `coupledTarget` inside `𝒜̄ = (ℤ/p)[y]/(f₀(y)^I)`. -/
theorem tower_copied_fourier_resolution
    (p G N A I a T S₀ m N_jet H Q K B_maps T_maps E_gaps Z_gap Λ r d scale w_mult Z_k copies : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hH : Γ ⊢[PRAAx] le one H)
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K)
    (norm : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (perm : Γ ⊢[PRAAx] routes T_maps B_maps Q r)
    (labels_ok : Γ ⊢[PRAAx] residueRouteFamily p H Q K E_gaps T_maps r) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T Q H Z_I K scale
    let Mc := copyMatrix p G Q H copies M
    let Tc := copiedRouteTable copies Q r T_maps
    let Wc := constantWeights (copies * H) w_mult
    Γ ⊢[PRAAx]
      gapFamily p G rI T N_jet (Q * copies) Mc Z_gap E_gaps Λ r d Wc (copies * H) ≐
        coupledTarget p G rI T N_jet (Q * copies) Z_gap E_gaps Tc Λ r d := by
  intro rI w_I Z_I M Mc Tc Wc
  let Y := fourierTable p G rI T Q H Z_I (oppositeTable H Q K) scale
  have posp := le_trans Common.one_le_two hp.andE₁
  have hG1 := le_trans Common.one_le_two hG
  have hrI : Γ ⊢[PRAAx] lt rI (pw p G) := generator_relation_lt p G _ posp
  have data := tower_residue_fourier_data p G N A I a T S₀ m H Q K B_maps T_maps E_gaps r scale w_mult Z_k
    hp hG hGI hI sizeG ha hA1 highp hm hH rootk inj norm perm labels_ok
  have routes_ok : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift r) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift (Q * copies))) ⟶
        lt (entry (entry (Syn.shift (Syn.shift (copiedRouteTable copies Q r T_maps))) (var 1)) (var 0))
          (Syn.shift (Syn.shift (Q * copies))))) := by
    ipra_enter [hi, hu] with [perm] using [subst_copiedRouteTable, subst_entry, PTm.subst_mul]
    let c' := Syn.shift (Syn.shift copies)
    let Q' := Syn.shift (Syn.shift Q)
    let T_maps' := Syn.shift (Syn.shift T_maps)
    let B_maps' := Syn.shift (Syn.shift B_maps)
    let r' := Syn.shift (Syn.shift r)
    have hpos : _ ⊢[PRAAx] c' ≐ succ (pred c') := pos_of_lt_mul_right hu
    have hu_mul : _ ⊢[PRAAx] lt (var 0) (c' * Q') := lt_congr (.eqRefl _) (mul_comm Q' c') hu
    have hq_lt : _ ⊢[PRAAx] lt (quo (var 0) c') Q' := Division.quo_lt_of_lt_mul hpos hu_mul
    have hperm_i := route_at T_maps' B_maps' Q' r' (var 1) perm hi
    have hs := site_map_at _ _ _ _ hperm_i.andE₁ hq_lt
    have hspec := copied_route_map_spec c' Q' (entry T_maps' (var 1)) (var 0) hu hs.andE₁
    have htab := copied_route_table_at c' Q' r' T_maps' (var 1) hi
    exact lt_congr (entry_congr htab (.eqRefl (var 0))).eqSymm (.eqRefl _) hspec.andE₁
  have grams_ok := copied_gram_family_of_dual_and_partners p G rI T Q H copies M Y E_gaps
    T_maps B_maps r w_mult posp perm data.andE₁ data.andE₂
  exact gap_family_coupled_resolution p G rI T N_jet (Q * copies) Mc Z_gap E_gaps Tc Λ r d Wc (copies * H)
    hp hG1 hrI routes_ok grams_ok

/-- Copied-matrix cyclotomic Fourier resolution at `Q = φ(H)`, `K = labels H`, `T_maps = forwardTable`. -/
theorem tower_copied_cyclotomic_fourier_resolution
    (p G N A I a T S₀ m N_jet H E_gaps Z_gap Λ r d scale w_mult Z_k copies : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))))
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one) :
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
    let Mc := copyMatrix p G (phi H) H copies M
    let Tc := copiedRouteTable copies (phi H) r (forwardTable p H E_gaps r)
    let Wc := constantWeights (copies * H) w_mult
    Γ ⊢[PRAAx]
      gapFamily p G rI T N_jet (phi H * copies) Mc Z_gap E_gaps Λ r d Wc (copies * H) ≐
        coupledTarget p G rI T N_jet (phi H * copies) Z_gap E_gaps Tc Λ r d :=
  tower_copied_fourier_resolution p G N A I a T S₀ m N_jet H (phi H) (labels H)
    (inverseTable p H E_gaps r) (forwardTable p H E_gaps r) E_gaps Z_gap Λ r d scale w_mult Z_k copies
    hp hG hGI hI sizeG ha hA1 highp hm hH rootk
    (distinct_labels H hH) norm
    (partner_permutations p H E_gaps r hH hp nd)
    (partner_labels p H E_gaps r hH hp nd)

/-- Copied-matrix cyclotomic Fourier resolution specialized to `monicWordSeq p a f N`. -/
theorem monic_word_seq_copied_cyclotomic_resolution
    (p G f N I a T S₀ m N_jet H E_gaps Z_gap Λ r d scale w_mult Z_k copies : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N)
    (hm : Γ ⊢[PRAAx] le I (pw p m))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let A := monicWordSeq p a f N
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one) :
    let A := monicWordSeq p a f N
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
    let Mc := copyMatrix p G (phi H) H copies M
    let Tc := copiedRouteTable copies (phi H) r (forwardTable p H E_gaps r)
    let Wc := constantWeights (copies * H) w_mult
    Γ ⊢[PRAAx]
      gapFamily p G rI T N_jet (phi H * copies) Mc Z_gap E_gaps Λ r d Wc (copies * H) ≐
        coupledTarget p G rI T N_jet (phi H * copies) Z_gap E_gaps Tc Λ r d :=
  tower_copied_cyclotomic_fourier_resolution p G N (monicWordSeq p a f N) I a T S₀ m N_jet
    H E_gaps Z_gap Λ r d scale w_mult Z_k copies
    hp hG hGI hI sizeG ha (monic_word_seq_top p a f N haN)
    (monic_word_seq_high_dvd p a f N p) hm hH nd rootk norm

/-- Unconditional 4-site copied Fourier resolution at `p = 3, H = 5, a = 4, A = cyclotomic5Seq N`. -/
theorem four_site_copied_fourier_resolution_p3_H5
    (G N I T S₀ m N_jet E_gaps Z_gap Λ r d copies : PTm n)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * four ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (sizeG : Γ ⊢[PRAAx] lt (succ G) N)
    (hm : Γ ⊢[PRAAx] le I (pw three m)) :
    let p := (three : PTm n)
    let H := (num 5 : PTm n)
    let a := (four : PTm n)
    let A := cyclotomic5Seq N
    let Z_k := basis p a one
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let w_I := coeffPower p G rI T (basis p G one) (pw p m)
    let Z_I := packedEval p G rI T w_I a Z_k
    let M := fourierTable p G rI T (phi H) H Z_I (labels H) one
    let Mc := copyMatrix p G (phi H) H copies M
    let Tc := copiedRouteTable copies (phi H) r (forwardTable p H E_gaps r)
    let Wc := constantWeights (copies * H) two
    Γ ⊢[PRAAx]
      gapFamily p G rI T N_jet (phi H * copies) Mc Z_gap E_gaps Λ r d Wc (copies * H) ≐
        coupledTarget p G rI T N_jet (phi H * copies) Z_gap E_gaps Tc Λ r d := by
  have h4G : Γ ⊢[PRAAx] le four G := le_congr (one_mul four) hGI (Common.mul_le_mul hI (le_refl four))
  have haN : Γ ⊢[PRAAx] lt four N := lt_of_le_of_lt h4G (lt_of_le_of_lt (le_succ_self G) sizeG)
  exact monic_word_seq_copied_cyclotomic_resolution three G (num 40) N I four T S₀ m N_jet
    (num 5) E_gaps Z_gap Λ r d one two (basis three four one) copies
    prime_three hG hGI hI sizeG (le_trans (le_succ_self two) (le_succ_self three)) haN hm
    one_le_num5_cf dvd_3_5_cf (cyclotomic5_separated_powers N S₀ haN) norm_p3_H5_cf

end CopiedFourierResolution

/-! ## Section 3: Copied Weighted Source Lift and Word Read -/

section CopiedWordRead

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Copied-matrix source lift across `copies * H` rows and `Q * copies` sites. -/
theorem tower_copied_weighted_source_lift
    (f_src : PTm 2)
    (p k F G N A D I E a S T S₀ U0 V S₂ d L y_src W_pre B H Q K B_maps T_maps E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k copies : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (supp_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T Q H Z_I K scale
      let Mc := copyMatrix p G Q H copies M
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) (Q * copies) Mc Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H)
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (perm : Γ ⊢[PRAAx] routes T_maps B_maps Q r)
    (labels_ok : Γ ⊢[PRAAx] residueRouteFamily p H Q K E_gaps T_maps r)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p k) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let Tc := copiedRouteTable copies Q r T_maps
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p k) F B) ≐
        coupledTarget p G rI T (wordLength d L) (Q * copies) Z_gap E_gaps Tc Λ_res r d_pow) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let P := weightedSum f_src q F (wordLength d L) (copies * H) (constantWeights (copies * H) w_mult) y_src
    let E_w := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    Γ ⊢[PRAAx]
      wordLow d L q F E_w two ⋏
      (jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L)
            (jetAdd q F (wordLength d L) (wordTable d L q F B)
              (jetAct q F R S (wordLength d L) (coeffPower q F R S X I) (wordTable d L q F E_w)))
            m_exp) ≐
        jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L) P m_exp)) := by
  intro q R X P E_w
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have hd : Γ ⊢[PRAAx] dvd p q :=
    dvd_congr_left (pw_one p) (pw_dvd_pw (Common.pos_of_one_le posp) hk)
  have hpred : Γ ⊢[PRAAx] rem (pred q) p ≐ pred p := pred_rem_of_dvd p q posp posq hd
  have hF1 := le_trans Common.one_le_two hF
  have hG1 := le_trans Common.one_le_two hG
  have hD : Γ ⊢[PRAAx] le one D := le_trans hI (le_congr (.eqRefl I) hIE (le_add_right I E))
  have haF : Γ ⊢[PRAAx] le a F := le_congr (one_mul a) hFD (Common.mul_le_mul hD (le_refl a))
  have haN : Γ ⊢[PRAAx] lt a N := lt_of_le_of_lt (le_trans haF (le_succ_self F)) size
  have hFG : Γ ⊢[PRAAx] G + E * a ≐ F :=
    (congrAdd hGI.eqSymm (.eqRefl (E * a))).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] I * a + E * a ≐ (I + E) * a).eqTrans
        ((congrMul hIE (.eqRefl a)).eqTrans hFD))
  have sizeG : Γ ⊢[PRAAx] lt (succ G) N :=
    lt_of_le_of_lt (le_congr (.eqRefl _)
      ((by ipra_ring : Γ ⊢[PRAAx] succ G + E * a ≐ succ (G + E * a)).eqTrans (congrSucc hFG))
      (le_add_right (succ G) (E * a))) size
  have leadq : Γ ⊢[PRAAx] rem (entry A a) q ≐ one :=
    (congrAp2 remF hA1 (.eqRefl q)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le posq) hq).andE₂
  have highp : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift p) (entry (Syn.shift A) (var 0))) := by
    ipra_enter [hiN, hai] with [hd, posp, posq] using [subst_entry]
    exact dvd_trans' (Common.pos_of_one_le posp) (Common.pos_of_one_le posq) hd
      ((high.allOpen.wk.wk.impE hiN).impE hai)
  let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
  let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
  let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
  let Z_I := packedEval p G rI T wI a Z_k
  let M := fourierTable p G rI T Q H Z_I K scale
  let Mc := copyMatrix p G Q H copies M
  have hrI : Γ ⊢[PRAAx] lt rI (pw p G) := generator_relation_lt p G _ posp
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have hom : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G rI T xI :=
    (tower_residue_parameter p q F G N A D I E a S T U0 h2p hq hd hF hFD size hG hGI hIE haN leadq high).andE₁
  have suppP : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) P :=
    weighted_sum_support wordMask f_src (pairT d L) q F (wordLength d L) (copies * H)
      (constantWeights (copies * H) w_mult) y_src supp_rows
  have vanishP : Γ ⊢[PRAAx] jetVanish q F (wordLength d L) P (wordBlock d L * two) :=
    weighted_sum_vanish f_src q F (wordLength d L) (copies * H)
      (constantWeights (copies * H) w_mult) y_src (wordBlock d L * two) vanish_rows
  have normP : Γ ⊢[PRAAx] jetAdd q F (wordLength d L) (jetZero q F (wordLength d L)) P ≐ P :=
    weighted_sum_normalized f_src q F (wordLength d L) (copies * H)
      (constantWeights (copies * H) w_mult) y_src posq
  have mapP : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI P ≐
      gapFamily p G rI T (wordLength d L) (Q * copies) Mc Z_gap E_gaps Λ_res r d_pow
        (constantWeights (copies * H) w_mult) (copies * H) :=
    jet_map_weighted_sum (composeBody projectBody packedEvalBody) f_src formSeriesBody q F R S p G rI T xI
      (wordLength d L) (copies * H) (constantWeights (copies * H) w_mult) y_src
      (familyData p G rI T (wordLength d L) (Q * copies) Mc Z_gap E_gaps Λ_res r d_pow)
      hq hF1 hR h2p hG1 hrI hom res_rows
  have fourier := tower_copied_fourier_resolution p G N A I a T S₀ m_frob (wordLength d L)
    H Q K B_maps T_maps E_gaps Z_gap Λ_res r d_pow scale w_mult Z_k copies
    hp hG hGI hI sizeG ha hA1 highp hm_frob hH rootk inj norm_f perm labels_ok
  have same : Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI P ≐
      jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI (wordTable d L q F B) :=
    (mapP.eqTrans fourier).eqTrans res_B.eqSymm
  exact tower_source_lift p q F G N A D I E a S T U0 V S₂ d L P B W_pre k m_exp
    h2p hq hd hpred hF hFD size hG hGI hIE haN leadq high inv suppP vanishP normP other same

/-- Scalar-unit specialization of `tower_copied_weighted_source_lift` for `U₀ = u·e₀` with `u·v ≡ 1 (mod q)`. -/
theorem tower_copied_weighted_source_lift_scalar
    (f_src : PTm 2)
    (p k F G N A D I E a S T S₀ u v S₂ d L y_src W_pre B H Q K B_maps T_maps E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k copies : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (supp_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T Q H Z_I K scale
      let Mc := copyMatrix p G Q H copies M
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) (Q * copies) Mc Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H)
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (perm : Γ ⊢[PRAAx] routes T_maps B_maps Q r)
    (labels_ok : Γ ⊢[PRAAx] residueRouteFamily p H Q K E_gaps T_maps r)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p k) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let Tc := copiedRouteTable copies Q r T_maps
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p k) F B) ≐
        coupledTarget p G rI T (wordLength d L) (Q * copies) Z_gap E_gaps Tc Λ_res r d_pow) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let V := coeffScale q F v (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let P := weightedSum f_src q F (wordLength d L) (copies * H) (constantWeights (copies * H) w_mult) y_src
    let E_w := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    Γ ⊢[PRAAx]
      wordLow d L q F E_w two ⋏
      (jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L)
            (jetAdd q F (wordLength d L) (wordTable d L q F B)
              (jetAct q F R S (wordLength d L) (coeffPower q F R S X I) (wordTable d L q F E_w)))
            m_exp) ≐
        jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L) P m_exp)) := by
  intro q U0 V R X P E_w
  have posp := le_trans Common.one_le_two hp.andE₁
  have posq : Γ ⊢[PRAAx] le one q := pw_one_le posp k
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm hp.andE₁) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ posq
  have inv := monic_scalar_unit_inverse q F R S u v hq hF1 hR huv
  exact tower_copied_weighted_source_lift f_src p k F G N A D I E a S T S₀ U0 V S₂ d L y_src W_pre B H Q K
    B_maps T_maps E_gaps Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k copies
    hp hk hF hFD size hG hGI hI hIE ha hA1 high inv supp_rows vanish_rows res_rows hm_frob hH
    rootk inj norm_f perm labels_ok other res_B

/-- Cyclotomic copied-matrix weighted source lift at `Q = φ(H)`, `K = labels H`, `T_maps = forwardTable`. -/
theorem tower_copied_cyclotomic_weighted_source_lift
    (f_src : PTm 2)
    (p k F G N A D I E a S T S₀ U0 V S₂ d L y_src W_pre B H E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k copies : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U0 V ≐ coeffUnit q F R S)
    (supp_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
      let Mc := copyMatrix p G (phi H) H copies M
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) (phi H * copies) Mc Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p k) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let Tc := copiedRouteTable copies (phi H) r (forwardTable p H E_gaps r)
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p k) F B) ≐
        coupledTarget p G rI T (wordLength d L) (phi H * copies) Z_gap E_gaps Tc Λ_res r d_pow) :
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let P := weightedSum f_src q F (wordLength d L) (copies * H) (constantWeights (copies * H) w_mult) y_src
    let E_w := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    Γ ⊢[PRAAx]
      wordLow d L q F E_w two ⋏
      (jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L)
            (jetAdd q F (wordLength d L) (wordTable d L q F B)
              (jetAct q F R S (wordLength d L) (coeffPower q F R S X I) (wordTable d L q F E_w)))
            m_exp) ≐
        jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L) P m_exp)) :=
  tower_copied_weighted_source_lift f_src p k F G N A D I E a S T S₀ U0 V S₂ d L y_src W_pre B H
    (phi H) (labels H) (inverseTable p H E_gaps r) (forwardTable p H E_gaps r) E_gaps Z_gap Λ_res r d_pow
    scale w_mult m_frob m_exp Z_k copies
    hp hk hF hFD size hG hGI hI hIE ha hA1 high inv supp_rows vanish_rows res_rows hm_frob hH
    rootk (distinct_labels H hH) norm_f
    (partner_permutations p H E_gaps r hH hp nd)
    (partner_labels p H E_gaps r hH hp nd)
    other res_B

/-- Scalar-unit specialization of `tower_copied_cyclotomic_weighted_source_lift` for `U₀ = u·e₀`. -/
theorem tower_copied_cyclotomic_weighted_source_lift_scalar
    (f_src : PTm 2)
    (p k F G N A D I E a S T S₀ u v S₂ d L y_src W_pre B H E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob m_exp Z_k copies : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p k)) (entry (Syn.shift A) (var 0))))
    (huv : Γ ⊢[PRAAx] rem (u * v) (pw p k) ≐ one)
    (supp_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p k
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
      let Mc := copyMatrix p G (phi H) H copies M
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) (phi H * copies) Mc Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p k) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let Tc := copiedRouteTable copies (phi H) r (forwardTable p H E_gaps r)
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p k) F B) ≐
        coupledTarget p G rI T (wordLength d L) (phi H * copies) Z_gap E_gaps Tc Λ_res r d_pow) :
    let q := pw p k
    let U0 := coeffScale q F u (basis q F zero)
    let V := coeffScale q F v (basis q F zero)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let P := weightedSum f_src q F (wordLength d L) (copies * H) (constantWeights (copies * H) w_mult) y_src
    let E_w := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    Γ ⊢[PRAAx]
      wordLow d L q F E_w two ⋏
      (jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L)
            (jetAdd q F (wordLength d L) (wordTable d L q F B)
              (jetAct q F R S (wordLength d L) (coeffPower q F R S X I) (wordTable d L q F E_w)))
            m_exp) ≐
        jetMul q F R S (wordLength d L) (wordTable d L q F W_pre)
          (jetExponential p k F R S X d (wordLength d L) P m_exp)) :=
  tower_copied_weighted_source_lift_scalar f_src p k F G N A D I E a S T S₀ u v S₂ d L y_src W_pre B H
    (phi H) (labels H) (inverseTable p H E_gaps r) (forwardTable p H E_gaps r) E_gaps Z_gap Λ_res r d_pow
    scale w_mult m_frob m_exp Z_k copies
    hp hk hF hFD size hG hGI hI hIE ha hA1 high huv supp_rows vanish_rows res_rows hm_frob hH
    rootk (distinct_labels H hH) norm_f
    (partner_permutations p H E_gaps r hH hp nd)
    (partner_labels p H E_gaps r hH hp nd)
    other res_B

/-- Copied-matrix cyclotomic word read from `scaledEntry` target at `k = d + d`, `m_exp = quo d two`. -/
theorem tower_copied_normalized_read_target
    (f_src : PTm 2)
    (p F G N A D I E a S T S₀ U0 V S₂ d L y_src W_pre B H E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob Z_k copies y j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] coeffMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (supp_rows :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
      let Mc := copyMatrix p G (phi H) H copies M
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) (phi H * copies) Mc Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p (d + d)) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let Tc := copiedRouteTable copies (phi H) r (forwardTable p H E_gaps r)
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p (d + d)) F B) ≐
        coupledTarget p G rI T (wordLength d L) (phi H * copies) Z_gap E_gaps Tc Λ_res r d_pow)
    (hsc :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      let P := weightedSum f_src q F (wordLength d L) (copies * H) (constantWeights (copies * H) w_mult) y_src
      let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
      Γ ⊢[PRAAx] scaledEntry p (d + d) F R S X d y (entry Y_src (wordIndex d L j d))) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let N_jet := wordLength d L
    let P := weightedSum f_src q F N_jet (copies * H) (constantWeights (copies * H) w_mult) y_src
    let Ew := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    let Y_pert := jetMul q F R S N_jet (wordTable d L q F W_pre)
      (jetExponential p (d + d) F R S X d N_jet
        (jetAdd q F N_jet (wordTable d L q F B)
          (jetAct q F R S N_jet (coeffPower q F R S X I) (wordTable d L q F Ew)))
        (quo d two))
    Γ ⊢[PRAAx] wordLow d L q F Ew two ⋏
      integral p (multiply (natCode q) y) ⋏
      (WordRead.normalizedRead p D d L F R S X V Y_pert j l ≐
        entry (clearedScalar p d F R S y) l) := by
  intro q R X N_jet P Ew Y_pert
  let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have hD : Γ ⊢[PRAAx] le one D := le_trans hI (le_congr (.eqRefl I) hIE (le_add_right I E))
  have sl := tower_copied_cyclotomic_weighted_source_lift f_src p (d + d) F G N A D I E a S T S₀ U0 V
    S₂ d L y_src W_pre B H E_gaps Z_gap Λ_res r d_pow scale w_mult m_frob (quo d two) Z_k copies
    hp hk hF hFD size hG hGI hI hIE ha hA1 high inv supp_rows vanish_rows res_rows hm_frob hH
    nd rootk norm_f other res_B
  have hsc' := tower_scaled_entry_target p F N A D a S U0 V d y (entry Y_src (wordIndex d L j d))
    hp hd hF hD hFD size hA1 high inv hsc
  have hnr := WordRead.normalized_read_of_entry p D d L F R S X V Y_pert Y_src j l
    (clearedScalar p d F R S y) sl.andE₂ hsc'.andE₂
  exact .andI sl.andE₁ (.andI hsc'.andE₁ hnr)

/-- Copied-matrix cyclotomic normalized word read from `towerEDigits` retraction conditions. -/
theorem tower_copied_normalized_read_of_retract
    (f_src : PTm 2)
    (p F G N A D I E a S T S₀ U0 V S₂ R0 S0 W C d L y_src W_pre B H E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob Z_k copies y j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] coeffMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (supp_rows :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
      let Mc := copyMatrix p G (phi H) H copies M
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) (phi H * copies) Mc Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p (d + d)) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let Tc := copiedRouteTable copies (phi H) r (forwardTable p H E_gaps r)
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p (d + d)) F B) ≐
        coupledTarget p G rI T (wordLength d L) (phi H * copies) Z_gap E_gaps Tc Λ_res r d_pow)
    (hpoly :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N A) a)
    (hW :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      Γ ⊢[PRAAx] W ≐ coeffAdd q F (basis q F one) (coeffMul q F R S X C))
    (htop :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0)
    (hhom :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a))
    (hR0 : Γ ⊢[PRAAx] lt R0 (pw (pw p (d + d)) a))
    (hv0 :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      let P := weightedSum f_src q F (wordLength d L) (copies * H) (constantWeights (copies * H) w_mult) y_src
      let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
      let v := coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y_src (wordIndex d L j d))
      Γ ⊢[PRAAx] entry (towerEDigits q F R S (basis q F one) X C N A D a S₂ U0 p v (d + d)) zero ≐
        clearedScalar p d a R0 S0 y)
    (hvpos :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      let P := weightedSum f_src q F (wordLength d L) (copies * H) (constantWeights (copies * H) w_mult) y_src
      let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
      let v := coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y_src (wordIndex d L j d))
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶ lt zero (var 0) ⟶
        entry (Syn.shift (towerEDigits q F R S (basis q F one) X C N A D a S₂ U0 p v (d + d))) (var 0) ≐
          coeffZero (Syn.shift q) (Syn.shift a))) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let N_jet := wordLength d L
    let P := weightedSum f_src q F N_jet (copies * H) (constantWeights (copies * H) w_mult) y_src
    let Ew := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    let Y_pert := jetMul q F R S N_jet (wordTable d L q F W_pre)
      (jetExponential p (d + d) F R S X d N_jet
        (jetAdd q F N_jet (wordTable d L q F B)
          (jetAct q F R S N_jet (coeffPower q F R S X I) (wordTable d L q F Ew)))
        (quo d two))
    Γ ⊢[PRAAx] wordLow d L q F Ew two ⋏
      (WordRead.normalizedRead p D d L F R S X V Y_pert j l ≐
        entry (clearedScalar p d F R S y) l) := by
  intro q R X N_jet P Ew Y_pert
  let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
  let v := coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y_src (wordIndex d L j d))
  have h2p := hp.andE₁
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have hD : Γ ⊢[PRAAx] le one D := le_trans hI (le_congr (.eqRefl I) hIE (le_add_right I E))
  have ha1 := le_trans Common.one_le_two ha
  have hposq : Γ ⊢[PRAAx] le one q := pw_one_le (le_trans Common.one_le_two h2p) (d + d)
  have hv_red : Γ ⊢[PRAAx] coeffScale q F one v ≐ v :=
    one_product q F R S _ _ hposq
  have hv_cleared := (tower_e_digits_eq_cleared_scalar p d F N A D a R S R0 S0 S₂ U0
    (basis q F one) X W C v y h2p hd hF hD ha1 hFD size hpoly (.eqRefl R) (.eqRefl X)
    (.eqRefl (basis q F one)) hW htop hhom hR0 hv_red hv0 hvpos).1
  have sl := tower_copied_cyclotomic_weighted_source_lift f_src p (d + d) F G N A D I E a S T S₀ U0 V
    S₂ d L y_src W_pre B H E_gaps Z_gap Λ_res r d_pow scale w_mult m_frob (quo d two) Z_k copies
    hp hk hF hFD size hG hGI hI hIE ha hA1 high inv supp_rows vanish_rows res_rows hm_frob hH
    nd rootk norm_f other res_B
  have hnr := WordRead.normalized_read_of_entry p D d L F R S X V Y_pert Y_src j l
    (clearedScalar p d F R S y) sl.andE₂ hv_cleared
  exact .andI sl.andE₁ hnr

/-- Combine `tower_copied_normalized_read_of_retract` with uniformizer unit adjustment
`X_tilde = t · X`, acting by `t^d` on `Y_pert`. -/
theorem tower_copied_unit_adjust_normalized_read
    (f_src : PTm 2)
    (p F G N A D I E a S T S₀ U0 V t tInv U1 V1 S₂ R0 S0 W C d L y_src W_pre B H E_gaps
      Z_gap Λ_res r d_pow scale w_mult m_frob Z_k copies y j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (hA1 : Γ ⊢[PRAAx] entry A a ≐ one)
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (Syn.shift a) (var 0) ⟶
      dvd (Syn.shift (pw p (d + d))) (entry (Syn.shift A) (var 0))))
    (inv :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] coeffMul q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S U0 V ≐
        coeffUnit q F (generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))) S)
    (ht_inv :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S t tInv ≐ coeffUnit q F R S)
    (hUV1 :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffMul q F R S U1 V1 ≐ coeffUnit q F R S)
    (htD :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffPower q F R S t D ≐ coeffMul q F R S U1 V)
    (hlt_idx : Γ ⊢[PRAAx] lt (wordIndex d L j d) (wordLength d L))
    (supp_rows :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetSupport wordMask (Syn.shift (pairT d L)) (Syn.shift q) (Syn.shift F)
          (Syn.shift (wordLength d L)) (inst2 f_src (var 0) (Syn.shift y_src))))
    (vanish_rows :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetVanish (Syn.shift q) (Syn.shift F) (Syn.shift (wordLength d L))
          (inst2 f_src (var 0) (Syn.shift y_src))
          (Syn.shift (wordBlock d L * two))))
    (res_rows :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let wI := coeffPower p G rI T (basis p G one) (pw p m_frob)
      let Z_I := packedEval p G rI T wI a Z_k
      let M := fourierTable p G rI T (phi H) H Z_I (labels H) scale
      let Mc := copyMatrix p G (phi H) H copies M
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (copies * H)) ⟶
        jetMap (composeBody projectBody packedEvalBody) (Syn.shift (wordLength d L)) (Syn.shift xI)
            (inst2 f_src (var 0) (Syn.shift y_src)) ≐
          inst2 formSeriesBody (var 0)
            (Syn.shift (familyData p G rI T (wordLength d L) (phi H * copies) Mc Z_gap E_gaps Λ_res r d_pow))))
    (hm_frob : Γ ⊢[PRAAx] le I (pw p m_frob))
    (hH : Γ ⊢[PRAAx] le one H) (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (rootk :
      let r1 := generatorRelation p a (residueVector p a A)
      Γ ⊢[PRAAx] separatedPowers p a r1 S₀ Z_k H)
    (norm_f : Γ ⊢[PRAAx] rem (H * w_mult * (scale * scale)) p ≐ one)
    (other : Γ ⊢[PRAAx] wordLow d L (pw p (d + d)) F B two)
    (res_B :
      let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
      let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
      let Tc := copiedRouteTable copies (phi H) r (forwardTable p H E_gaps r)
      Γ ⊢[PRAAx] jetMap (composeBody projectBody packedEvalBody) (wordLength d L) xI
          (wordTable d L (pw p (d + d)) F B) ≐
        coupledTarget p G rI T (wordLength d L) (phi H * copies) Z_gap E_gaps Tc Λ_res r d_pow)
    (hpoly :
      let q := pw p (d + d)
      Γ ⊢[PRAAx] polyMonic q two (weightedRoot q zero zero) S₂ N (scalarImage q two N A) a)
    (hW :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      Γ ⊢[PRAAx] W ≐ coeffAdd q F (basis q F one) (coeffMul q F R S X C))
    (htop :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U0)
    (hhom :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      Γ ⊢[PRAAx] coeffHom packedEvalBody q a R0 S0 q F R S (packedEvalData q F R S W a))
    (hR0 : Γ ⊢[PRAAx] lt R0 (pw (pw p (d + d)) a))
    (hv0 :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      let P := weightedSum f_src q F (wordLength d L) (copies * H) (constantWeights (copies * H) w_mult) y_src
      let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
      let v := coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y_src (wordIndex d L j d))
      Γ ⊢[PRAAx] entry (towerEDigits q F R S (basis q F one) X C N A D a S₂ U0 p v (d + d)) zero ≐
        clearedScalar p d a R0 S0 y)
    (hvpos :
      let q := pw p (d + d)
      let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
      let X := packedEval q F R S (basis q F one) (succ a) A
      let P := weightedSum f_src q F (wordLength d L) (copies * H) (constantWeights (copies * H) w_mult) y_src
      let Y_src := extendedSource p d L F R S X (wordTable d L q F W_pre) P
      let v := coeffMul q F R S (degreeFactor q F R S X V D d) (entry Y_src (wordIndex d L j d))
      Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶ lt zero (var 0) ⟶
        entry (Syn.shift (towerEDigits q F R S (basis q F one) X C N A D a S₂ U0 p v (d + d))) (var 0) ≐
          coeffZero (Syn.shift q) (Syn.shift a))) :
    let q := pw p (d + d)
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U0))
    let X := packedEval q F R S (basis q F one) (succ a) A
    let N_jet := wordLength d L
    let P := weightedSum f_src q F N_jet (copies * H) (constantWeights (copies * H) w_mult) y_src
    let Ew := towerWordResidual p q F R S S₂ N A a I E G V d L P (wordTable d L q F B)
    let Y_pert := jetMul q F R S N_jet (wordTable d L q F W_pre)
      (jetExponential p (d + d) F R S X d N_jet
        (jetAdd q F N_jet (wordTable d L q F B)
          (jetAct q F R S N_jet (coeffPower q F R S X I) (wordTable d L q F Ew)))
        (quo d two))
    let Y_tilde := jetAct q F R S N_jet (coeffPower q F R S t d) Y_pert
    Γ ⊢[PRAAx] wordLow d L q F Ew two ⋏
      (WordRead.normalizedRead p D d L F R S (coeffMul q F R S t X) V1 Y_tilde j l ≐
        entry (clearedScalar p d F R S y) l) := by
  intro q R X N_jet P Ew Y_pert Y_tilde
  have h2p := hp.andE₁
  have posp := le_trans Common.one_le_two h2p
  have hk : Γ ⊢[PRAAx] le one (d + d) := le_trans hd (le_add_right d d)
  have hq : Γ ⊢[PRAAx] le two q :=
    le_trans (le_congr (.eqRefl two) (pw_one p).eqSymm h2p) (pw_le_pw_exp posp hk)
  have hF1 := le_trans Common.one_le_two hF
  have hD : Γ ⊢[PRAAx] le one D := le_trans hI (le_congr (.eqRefl I) hIE (le_add_right I E))
  have hR : Γ ⊢[PRAAx] lt R (pw q F) := generator_relation_lt q F _ (le_trans Common.one_le_two hq)
  have hread := tower_copied_normalized_read_of_retract f_src p F G N A D I E a S T S₀ U0 V S₂ R0 S0 W C d L
    y_src W_pre B H E_gaps Z_gap Λ_res r d_pow scale w_mult m_frob Z_k copies y j l
    hp hd hF hFD size hG hGI hI hIE ha hA1 high inv supp_rows vanish_rows res_rows hm_frob hH
    nd rootk norm_f other res_B hpoly hW htop hhom hR0 hv0 hvpos
  have hadj := tower_unit_adjust_normalized_read p D d L F R S t tInv V U1 V1 X Y_pert j l
    hq hF1 hR hD ht_inv hUV1 htD hlt_idx
  exact .andI hread.andE₁ (hadj.eqTrans hread.andE₂)

end CopiedWordRead

#print axioms copied_route_map_at
#print axioms copied_route_table_at
#print axioms copied_route_map_spec
#print axioms copied_site_map
#print axioms copied_routes
#print axioms tower_copied_fourier_resolution
#print axioms tower_copied_cyclotomic_fourier_resolution
#print axioms monic_word_seq_copied_cyclotomic_resolution
#print axioms four_site_copied_fourier_resolution_p3_H5
#print axioms tower_copied_weighted_source_lift
#print axioms tower_copied_weighted_source_lift_scalar
#print axioms tower_copied_cyclotomic_weighted_source_lift
#print axioms tower_copied_cyclotomic_weighted_source_lift_scalar
#print axioms tower_copied_normalized_read_target
#print axioms tower_copied_normalized_read_of_retract
#print axioms tower_copied_unit_adjust_normalized_read

end LeanProofs.IPRA.Algebra.FiniteSeries
