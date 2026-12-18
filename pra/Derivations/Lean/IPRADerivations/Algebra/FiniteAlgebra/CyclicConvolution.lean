import IPRADerivations.Algebra.FiniteAlgebra.CyclicAction
import IPRADerivations.Algebra.FiniteAlgebra.RationalBasisExpansion
import IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedCommonDenominator
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ShiftedDivisors
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Foundations.SignedSumLemmas

/-! # Cyclic convolution, conjugation, commutativity, and common-denominator representations

Specializes `rationalProduct (cyclicTensor m) m` to a single bounded rational
convolution sum over `modSub m c i`, proves commutativity of rational products
for symmetric tensors and for `cyclicTensor m`, defines rational cyclic
conjugation `cyclicConjugate m X`, and clears arbitrary rational vectors over a
common positive denominator `vectorDenominator m Y` so signed cyclic
convolutions determine canonical rational product coordinates directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraEmbedding
  (basisProductEntry subst_basisProductEntry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts (subst_data)
open LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors
  (modSub subst_modSub modSub_lt rem_add_modSub modSub_mod_left modSub_add_cancel)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply recode subst_recode recode_guard recode_value
  represents subst_represents multiply_guard multiply_value)
open RationalAlgebra (multiply_congr multiply_commutative positive_product)
open RationalArgmin (rationalEq denominator_positive)
open RationalDivision (multiply_recode_right rationalEq_of_eq)
open RationalGaussianEmbedding (rational_cross)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalRepresentations (represents_self represents_multiply)
open RationalSignedCommonDenominator (represented_normalize rescale sum_normalize)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)
open RationalFiniteSum (sum subst_sum)
open RationalFiniteFubini (row column rowSumBody columnSumBody row_sum_at column_sum_at
  rowFirst columnFirst)
open GaussianRationalFubini (rowBody columnBody row_entry column_entry)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open private rationalBody term term_at vectorBody from
  IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private data from IPRADerivations.Algebra.FiniteAlgebra.ResidueProducts

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ## Canonical code equality from fraction representations -/

/-- Two canonical (`wellFormed`) rational codes whose fraction representations
satisfy cross-multiplied equality over positive denominators are literally equal. -/
theorem wellFormed_eq_of_represents {a b D₁ D₂ : PTm n} {u₁ u₂ : ZT n}
    (hD₁ : Γ ⊢[PRAAx] le one D₁) (hD₂ : Γ ⊢[PRAAx] le one D₂)
    (wfa : Γ ⊢[PRAAx] wellFormed a) (wfb : Γ ⊢[PRAAx] wellFormed b)
    (ha : Γ ⊢[PRAAx] represents a u₁ D₁) (hb : Γ ⊢[PRAAx] represents b u₂ D₂)
    (heq : Γ ⊢[PRAAx] ZT.eq (u₁ * ZT.ofNat D₂) (u₂ * ZT.ofNat D₁)) :
    Γ ⊢[PRAAx] a ≐ b := by
  let E := D₁ * D₂
  have hE : Γ ⊢[PRAAx] le one E := positive_product hD₁ hD₂
  have haE : Γ ⊢[PRAAx] represents a (u₁ * ZT.ofNat D₂) E := by
    apply ZT.derive
    have e := ZT.toZ_eq ha
    simp only [E, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at e ⊢
    linear_combination 𝔞 D₂ * e
  have hbE : Γ ⊢[PRAAx] represents b (u₁ * ZT.ofNat D₂) E := by
    apply ZT.derive
    have e := ZT.toZ_eq hb
    have ec := ZT.toZ_eq heq
    simp only [E, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at e ec ⊢
    linear_combination 𝔞 (denominatorOf b) * ec + 𝔞 D₁ * e
  exact (represented_normalize a E (u₁ * ZT.ofNat D₂) hE wfa haE).eqTrans
    (represented_normalize b E (u₁ * ZT.ofNat D₂) hE wfb hbE).eqSymm

/-- `normalize` depends only on the cross-multiplied fraction value over positive denominators. -/
theorem normalize_congr_cross {u₁ u₂ : ZT n} {D₁ D₂ : PTm n}
    (hD₁ : Γ ⊢[PRAAx] le one D₁) (hD₂ : Γ ⊢[PRAAx] le one D₂)
    (heq : Γ ⊢[PRAAx] ZT.eq (u₁ * ZT.ofNat D₂) (u₂ * ZT.ofNat D₁)) :
    Γ ⊢[PRAAx] normalize u₁ D₁ ≐ normalize u₂ D₂ :=
  wellFormed_eq_of_represents hD₁ hD₂
    (normalize_well_formed u₁ D₁ hD₁) (normalize_well_formed u₂ D₂ hD₂)
    (normalize_preserves_value u₁ D₁ hD₁) (normalize_preserves_value u₂ D₂ hD₂) heq

/-- Cancelling a positive natural factor from both numerator and denominator of `normalize`. -/
theorem normalize_cancel_left {K D : PTm n} {u : ZT n}
    (hK : Γ ⊢[PRAAx] le one K) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] normalize (ZT.ofNat K * u) (K * D) ≐ normalize u D :=
  normalize_congr_cross (positive_product hK hD) hD (by
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ring)

/-! ## Commutativity of rational finite-algebra products -/

private theorem column_eq_swapped_row (T m X Y j l : PTm n)
    (hj : Γ ⊢[PRAAx] lt j m)
    (hsym : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      basisProductEntry (Syn.shift T) (var 0) (Syn.shift j) (Syn.shift l) ≐
        basisProductEntry (Syn.shift T) (Syn.shift j) (var 0) (Syn.shift l))) :
    Γ ⊢[PRAAx] column rationalBody j m (data T X Y l) ≐
      row rationalBody j m (data T Y X l) := by
  let _ := hj
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT, subst_data]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let i : PTm (n + 1) := var 0
  let Δ := lt i (S m) :: Γ.map Fm.shift
  have heL : Δ ⊢[PRAAx] inst3 rationalBody i
      (fstT (pairT (S j) (data (S T) (S X) (S Y) (S l))))
      (sndT (pairT (S j) (data (S T) (S X) (S Y) (S l)))) ≐
      term (S T) (S X) (S Y) i (S j) (S l) := by
    have c0 : Δ ⊢[PRAAx] inst3 rationalBody i
        (fstT (pairT (S j) (data (S T) (S X) (S Y) (S l))))
        (sndT (pairT (S j) (data (S T) (S X) (S Y) (S l)))) ≐
        inst3 rationalBody i (S j) (data (S T) (S X) (S Y) (S l)) :=
      congrInst3 rationalBody (.eqRefl i) (fst_pair _ _) (snd_pair _ _)
    have t0 := term_at (Γ := Δ) (S T) (S X) (S Y) i (S j) (S l)
    exact c0.eqTrans ((congrInst3 rationalBody (fst_pair i _).eqSymm (.eqRefl _)
      (snd_pair i _).eqSymm).eqTrans t0)
  have heR : Δ ⊢[PRAAx] inst3 rationalBody
      (fstT (pairT (S j) (data (S T) (S Y) (S X) (S l)))) i
      (sndT (pairT (S j) (data (S T) (S Y) (S X) (S l)))) ≐
      term (S T) (S Y) (S X) (S j) i (S l) :=
    term_at (S T) (S Y) (S X) (S j) i (S l)
  have hTij : Δ ⊢[PRAAx] basisProductEntry (S T) i (S j) (S l) ≐
      basisProductEntry (S T) (S j) i (S l) := hsym.allOpen.wk.impE hi
  have hmid : Δ ⊢[PRAAx] term (S T) (S X) (S Y) i (S j) (S l) ≐
      term (S T) (S Y) (S X) (S j) i (S l) :=
    multiply_congr (multiply_commutative (entry (S X) i) (entry (S Y) (S j))) (natCode_congr hTij)
  exact heL.eqTrans (hmid.eqTrans heR.eqSymm)

/-- Rational product commutativity at coordinate `l` whenever slice `l` of `T` is symmetric. -/
theorem rational_coordinate_comm (T m X Y l : PTm n)
    (hsym : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        basisProductEntry (Syn.shift (Syn.shift T)) (var 0) (var 1) (Syn.shift (Syn.shift l)) ≐
          basisProductEntry (Syn.shift (Syn.shift T)) (var 1) (var 0) (Syn.shift (Syn.shift l))))) :
    Γ ⊢[PRAAx] rationalCoordinate T m X Y l ≐ rationalCoordinate T m Y X l := by
  refine (RationalFiniteFubini.fubini rationalBody m m (data T X Y l)).eqTrans ?_
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT, subst_data]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let j : PTm (n + 1) := var 0
  have hj_sym := hsym.allOpen.wk.impE hj
  exact (column_sum_at rationalBody j (S m) (data (S T) (S X) (S Y) (S l))).eqTrans
    ((column_eq_swapped_row (S T) (S m) (S X) (S Y) j (S l) hj hj_sym).eqTrans
      (row_sum_at rationalBody j (S m) (data (S T) (S Y) (S X) (S l))).eqSymm)

/-- Rational multiplication in `cyclicTensor m` is commutative as a packed rational vector code. -/
theorem cyclic_product_comm (m X Y : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor m) m X Y ≐
      rationalProduct (cyclicTensor m) m Y X := by
  refine packed_vectors_eq_of_entries m _ _ ⟨vectorBody, _, rfl⟩ ⟨vectorBody, _, rfl⟩ ?_
  ipra_enter [hl] using [subst_rationalProduct, subst_cyclicTensor]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let l : PTm (n + 1) := var 0
  let Δ₁ := lt l (S m) :: Γ.map Fm.shift
  refine (rational_product_at (cyclicTensor (S m)) (S m) (S X) (S Y) l hl).eqTrans
    (Prf.eqTrans ?_ (rational_product_at (cyclicTensor (S m)) (S m) (S Y) (S X) l hl).eqSymm)
  refine rational_coordinate_comm (cyclicTensor (S m)) (S m) (S X) (S Y) l ?_
  refine .allI (.impI (.allI (.impI ?_)))
  let S2 (v : PTm (n + 1)) := Syn.subst (fun k => var k.succ) v
  let S3 (v : PTm (n + 2)) := Syn.subst (fun k => var k.succ) v
  let i : PTm (n + 3) := var 0
  let j : PTm (n + 3) := var 1
  let m3 : PTm (n + 3) := S3 (S2 (S m))
  let l3 : PTm (n + 3) := S3 (S2 l)
  let Δ₃ : List (Fm PTm (n + 3)) :=
    lt i (Syn.shift (Syn.shift (S m))) ::
      (lt (var 0) (Syn.shift (S m))).shift ::
        ((Δ₁.map Fm.shift).map Fm.shift)
  have hi : Δ₃ ⊢[PRAAx] lt i m3 := by
    simpa only [Δ₃, i, m3, S3, S2, Syn.shift] using (Prf.hyp0 : Δ₃ ⊢[PRAAx] _)
  have hj : Δ₃ ⊢[PRAAx] lt j m3 := by
    simpa [Δ₃, j, m3, S3, S2, Fm.shift, subst_lt, Syn.subst_var, Syn.shift, Fin.succ_zero_eq_one] using
      (Prf.hyp (List.Mem.tail _ (List.Mem.head _)) :
        Δ₃ ⊢[PRAAx] (lt (var 0) (Syn.shift (S m))).shift)
  have hl3 : Δ₃ ⊢[PRAAx] lt l3 m3 := by
    simpa [Δ₃, Δ₁, l3, m3, l, S3, S2, S, Fm.shift, subst_lt, Syn.subst_var, Syn.shift] using
      hl.shift.shift.wk.wk
  have e1 := cyclic_tensor_at m3 i j l3 hi hj hl3
  have e2 := cyclic_tensor_at m3 j i l3 hj hi hl3
  have hcomm : Δ₃ ⊢[PRAAx] eqb l3 (rem (i + j) m3) ≐ eqb l3 (rem (j + i) m3) :=
    Common.congrEqb (.eqRefl l3) (congrAp2 remF (add_comm i j) (.eqRefl m3))
  simpa only [Δ₃, Δ₁, List.map_cons, m3, l3, i, j, S3, S2, Syn.shift, subst_cyclicTensor] using
    e1.eqTrans (hcomm.eqTrans e2.eqSymm)

/-! ## Single-sum cyclic convolution formula -/

private def cyclicConvRationalBody : PTm 2 :=
  multiply (entry (fstT (sndT (sndT (var 1)))) (var 0))
    (entry (sndT (sndT (sndT (var 1)))) (modSub (fstT (var 1)) (fstT (sndT (var 1))) (var 0)))

private theorem cyclicConvRationalBody_at (m c X Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 cyclicConvRationalBody i (pairT m (pairT c (pairT X Y))) ≐
      multiply (entry X i) (entry Y (modSub m c i)) := by
  ipra_eval [cyclicConvRationalBody, subst_multiply, subst_entry, subst_modSub]

/-- Rational cyclic convolution sum `∑_{i < m} X_i · Y_{(c - i) mod m}`. -/
def cyclicConvRational (m c X Y : PTm n) : PTm n :=
  sum cyclicConvRationalBody m (pairT m (pairT c (pairT X Y)))

ipra_subst cyclicConvRational [subst_sum, subst_pairT]

/-- Coordinate `c < m` of `rationalCoordinate (cyclicTensor m) m X Y` reduces to the
single bounded sum `cyclicConvRational m c X Y`. -/
theorem cyclic_coordinate_eq_conv (m X Y c : PTm n) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] rationalCoordinate (cyclicTensor m) m X Y c ≐ cyclicConvRational m c X Y := by
  have hm_pos : Γ ⊢[PRAAx] m ≐ succ (pred m) :=
    Common.pos_of_one_le (le_trans (Common.one_le_succ c) hc)
  unfold rationalCoordinate rowFirst cyclicConvRational
  refine rational_sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hc, hm_pos] using [subst_pairT, subst_data, subst_cyclicTensor]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let i : PTm (n + 1) := var 0
  let j : PTm (n + 1) := modSub (S m) (S c) i
  have hj := modSub_lt hm_pos (S c) i
  have hij := (rem_add_modSub hm_pos (S c) i).eqTrans (Division.div_mod_of_lt hm_pos hc).andE₂
  have hrot := (entry_congr (.eqRefl _) hij.eqSymm).eqTrans
    (cyclic_basis_rotation (S m) i (S Y) j hi hj)
  have hrow := (row_sum_at rationalBody i (S m) (data (cyclicTensor (S m)) (S X) (S Y) (S c))).eqTrans
    ((product_row_basis (cyclicTensor (S m)) (S m) (S X) (S Y) i (S c) hi hc).eqTrans
      ((multiply_congr (.eqRefl _) hrot).eqTrans (multiply_recode_right _ _)))
  exact hrow.eqTrans (cyclicConvRationalBody_at (S m) (S c) (S X) (S Y) i).eqSymm

/-- Coordinate `c < m` of `rationalProduct (cyclicTensor m) m X Y` equals `cyclicConvRational m c X Y`. -/
theorem cyclic_product_at_conv (m X Y c : PTm n) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor m) m X Y) c ≐ cyclicConvRational m c X Y :=
  (rational_product_at (cyclicTensor m) m X Y c hc).eqTrans (cyclic_coordinate_eq_conv m X Y c hc)

/-- If `X` and `Y` are represented over positive common denominators `D₁` and `D₂` by signed
bodies `A` and `B`, and `C` represents the pointwise product `A(u, x) · B(modSub m c u, y)`,
then coordinate `c < m` of `rationalProduct (cyclicTensor m) m X Y` is literally
`normalize (C.sum m z) (D₁ * D₂)`. -/
theorem cyclic_product_represented (A B C : ZB) {m X Y x y z D₁ D₂ c : PTm n}
    (hD₁ : Γ ⊢[PRAAx] le one D₁) (hD₂ : Γ ⊢[PRAAx] le one D₂)
    (hc : Γ ⊢[PRAAx] lt c m)
    (hX : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      represents (entry (Syn.shift X) (var 0)) (A.val (var 0) (Syn.shift x)) (Syn.shift D₁)))
    (hY : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      represents (entry (Syn.shift Y) (var 0)) (B.val (var 0) (Syn.shift y)) (Syn.shift D₂)))
    (hC : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      ZT.eq (C.val (var 0) (Syn.shift z))
        (A.val (var 0) (Syn.shift x) *
          B.val (modSub (Syn.shift m) (Syn.shift c) (var 0)) (Syn.shift y)))) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor m) m X Y) c ≐
      normalize (C.sum m z) (D₁ * D₂) := by
  have hm_pos : Γ ⊢[PRAAx] m ≐ succ (pred m) :=
    Common.pos_of_one_le (le_trans (Common.one_le_succ c) hc)
  refine (cyclic_product_at_conv m X Y c hc).eqTrans ?_
  unfold cyclicConvRational
  refine sum_normalize cyclicConvRationalBody C m (pairT m (pairT c (pairT X Y))) z (D₁ * D₂)
    (positive_product hD₁ hD₂) ?_
  ipra_enter [hi] with [hm_pos] using [subst_represents, subst_pairT, ZB.subst_val, PTm.subst_mul]
  let S (v : PTm n) := Syn.subst (fun k => var k.succ) v
  let i : PTm (n + 1) := var 0
  let j : PTm (n + 1) := modSub (S m) (S c) i
  let Δ := lt i (S m) :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j (S m) := modSub_lt hm_pos (S c) i
  have rX : Δ ⊢[PRAAx] represents (entry (S X) i) (A.val i (S x)) (S D₁) :=
    hX.allOpen.wk.impE hi
  have hY_eq : (lt (var 0) (Syn.shift (S m)) ⟶
      represents (entry (Syn.shift (S Y)) (var 0)) (B.val (var 0) (Syn.shift (S y)))
        (Syn.shift (S D₂))).subst (Syn.inst j) =
      (lt j (S m) ⟶ represents (entry (S Y) j) (B.val j (S y)) (S D₂)) := by
    simp only [Fm.subst_imp, subst_lt, subst_represents, subst_entry, ZB.subst_val,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  have rY : Δ ⊢[PRAAx] represents (entry (S Y) j) (B.val j (S y)) (S D₂) := by
    have hY_sh : Δ ⊢[PRAAx]
        Fm.all (lt (var 0) (Syn.shift (S m)) ⟶
          represents (entry (Syn.shift (S Y)) (var 0)) (B.val (var 0) (Syn.shift (S y)))
            (Syn.shift (S D₂))) := by
      simpa only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_lt, subst_represents, subst_entry,
        ZB.subst_val, Syn.subst_var, Syn.up_zero, Syn.up_succ, Syn.subst_shift,
        Syn.shift_subst, S] using hY.shift.wk
    exact (hY_eq ▸ Prf.allE j hY_sh).impE hj
  have rMul := represents_multiply (entry (S X) i) (entry (S Y) j)
    (A.val i (S x)) (B.val j (S y)) (S D₁) (S D₂) rX rY
  have eBody := cyclicConvRationalBody_at (Γ := Δ) (S m) (S c) (S X) (S Y) i
  have eC : Δ ⊢[PRAAx] ZT.eq (C.val i (S z)) (A.val i (S x) * B.val j (S y)) := by
    simpa only [j, S, Syn.shift, ZT.subst_eq, ZT.subst_mul, ZB.subst_val, subst_modSub] using
      hC.allOpen.wk.impE hi
  have rBody : Δ ⊢[PRAAx] represents (inst2 cyclicConvRationalBody i
      (pairT (S m) (pairT (S c) (pairT (S X) (S Y)))))
      (A.val i (S x) * B.val j (S y)) (S D₁ * S D₂) := by
    ipra_rw [eBody] using [subst_represents, ZB.subst_val, subst_modSub]
    exact rMul
  apply ZT.derive
  have e1 := ZT.toZ_eq rBody
  have e2 := ZT.toZ_eq eC
  simp only [ZT.toZ_mul] at e1 e2 ⊢
  rw [e2]
  exact e1

/-! ## Clearing an arbitrary rational vector over a common positive denominator -/

private def entryDenBody : PTm 2 := denominatorOf (entry (var 1) (var 0))

private theorem entryDenBody_at (Y i : PTm n) :
    inst2 entryDenBody i Y = denominatorOf (entry Y i) := by
  simp [entryDenBody, inst2, subst_denominatorOf, subst_entry]

/-- Product of all live entry denominators `∏_{i < m} denominatorOf (entry Y i)`. -/
def vectorDenominator (m Y : PTm n) : PTm n := ap2 (prodF entryDenBody) m Y

ipra_subst vectorDenominator [subst_ap2]

/-- `1 ≤ vectorDenominator m Y` unconditionally for every `m` and `Y`. -/
theorem vectorDenominator_pos (m Y : PTm n) :
    Γ ⊢[PRAAx] le one (vectorDenominator m Y) := by
  refine prod_one_le_bounded entryDenBody Y m ?_
  ipra_enter [_hi]
  rw [entryDenBody_at]
  exact denominator_positive _

/-- Explicit cofactor of `denominatorOf (entry Y i)` in `vectorDenominator m Y` for `i < m`. -/
def cofactorAt (m Y i : PTm n) : PTm n :=
  ap2 (prodF entryDenBody) i Y *
    ap2 (prodF (offB entryDenBody)) (monus m (succ i)) (pairT (succ i) Y)

ipra_subst cofactorAt [PTm.subst_mul, subst_ap2, PTm.subst_monus, PTm.subst_succ, subst_pairT]

/-- For every `i < m`, `vectorDenominator m Y ≐ denominatorOf (entry Y i) * cofactorAt m Y i`. -/
theorem vectorDenominator_eq_mul (m Y i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] vectorDenominator m Y ≐ denominatorOf (entry Y i) * cofactorAt m Y i := by
  have hm : Γ ⊢[PRAAx] m ≐ succ i + monus m (succ i) := eq_add_of_le hi
  have hsp := prod_split_at (Γ := Γ) entryDenBody (succ i) (monus m (succ i)) Y
  have hsucc : Γ ⊢[PRAAx] ap2 (prodF entryDenBody) (succ i) Y ≐
      ap2 (prodF entryDenBody) i Y * denominatorOf (entry Y i) := by
    have ps := prod_succ (Γ := Γ) entryDenBody i Y
    rwa [show Syn.subst ![i, Y] entryDenBody = inst2 entryDenBody i Y from rfl,
      entryDenBody_at] at ps
  refine (congrAp2 (prodF entryDenBody) hm (.eqRefl Y)).eqTrans
    (hsp.eqTrans ((congrMul hsucc (.eqRefl _)).eqTrans ?_))
  unfold cofactorAt
  ipra_ring

/-- Signed numerator body of `Y` scaled to `vectorDenominator m Y`, taking parameter `pairT m Y`. -/
def scaledNumeratorZB : ZB :=
  ⟨cofactorAt (fstT (var 1)) (sndT (var 1)) (var 0) *
      fstT (fstT (entry (sndT (var 1)) (var 0))),
   cofactorAt (fstT (var 1)) (sndT (var 1)) (var 0) *
      sndT (fstT (entry (sndT (var 1)) (var 0)))⟩

theorem scaledNumeratorZB_val (m Y i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (scaledNumeratorZB.val i (pairT m Y))
      (ZT.ofNat (cofactorAt m Y i) * numeratorOf (entry Y i)) := by
  have hp : Γ ⊢[PRAAx] (scaledNumeratorZB.val i (pairT m Y)).pos ≐
      cofactorAt m Y i * (numeratorOf (entry Y i)).pos := by
    change Γ ⊢[PRAAx] inst2 scaledNumeratorZB.pos i (pairT m Y) ≐ _
    unfold scaledNumeratorZB numeratorOf
    ipra_eval [subst_cofactorAt, subst_entry, subst_fstT, subst_sndT]
  have hn : Γ ⊢[PRAAx] (scaledNumeratorZB.val i (pairT m Y)).neg ≐
      cofactorAt m Y i * (numeratorOf (entry Y i)).neg := by
    change Γ ⊢[PRAAx] inst2 scaledNumeratorZB.neg i (pairT m Y) ≐ _
    unfold scaledNumeratorZB numeratorOf
    ipra_eval [subst_cofactorAt, subst_entry, subst_fstT, subst_sndT]
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [ZT.toZ, natEq hp, natEq hn, Q.mk_mul, map_mul]
  ring

/-- Every entry `i < m` of `Y` is represented by `scaledNumeratorZB` over `vectorDenominator m Y`. -/
theorem vector_entry_represents (m Y i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] represents (entry Y i) (scaledNumeratorZB.val i (pairT m Y))
      (vectorDenominator m Y) := by
  have hd := vectorDenominator_eq_mul m Y i hi
  have hv := scaledNumeratorZB_val (Γ := Γ) m Y i
  apply ZT.derive
  rw [ZT.toZ_mul, ZT.toZ_mul, ZT.toZ_eq hv]
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, natEq hd, Q.mk_mul, map_mul]
  ring

/-- Equal rational entries `rationalEq (entry Y a) (entry Y b)` at `a, b < m` yield equal
`scaledNumeratorZB` values. -/
theorem scaledNumerator_eq_of_rationalEq {m Y a b : PTm n}
    (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b m)
    (heq : Γ ⊢[PRAAx] rationalEq (entry Y a) (entry Y b)) :
    Γ ⊢[PRAAx] ZT.eq (scaledNumeratorZB.val a (pairT m Y))
      (scaledNumeratorZB.val b (pairT m Y)) := by
  let D := vectorDenominator m Y
  have hD_pos : Γ ⊢[PRAAx] D ≐ succ (pred D) :=
    Common.pos_of_one_le (vectorDenominator_pos m Y)
  refine ZT.cancel_pos hD_pos ?_
  apply ZT.derive
  have cross := ZT.toZ_eq (rational_cross (entry Y a) (entry Y b) heq)
  have da := natEq (vectorDenominator_eq_mul m Y a ha)
  have db := natEq (vectorDenominator_eq_mul m Y b hb)
  have va := ZT.toZ_eq (scaledNumeratorZB_val (Γ := Γ) m Y a)
  have vb := ZT.toZ_eq (scaledNumeratorZB_val (Γ := Γ) m Y b)
  rw [ZT.toZ_mul, ZT.toZ_mul, va, vb]
  simp only [ZT.toZ_mul, ZT.toZ_ofNat] at cross ⊢
  have hDa : 𝔞 D = 𝔞 (denominatorOf (entry Y a)) * 𝔞 (cofactorAt m Y a) := by
    simpa only [D, Q.mk_mul, map_mul] using da
  have hDb : 𝔞 D = 𝔞 (denominatorOf (entry Y b)) * 𝔞 (cofactorAt m Y b) := by
    simpa only [D, Q.mk_mul, map_mul] using db
  calc
    𝔞 D * (𝔞 (cofactorAt m Y a) * ZT.toZ Γ (numeratorOf (entry Y a)))
        = 𝔞 (cofactorAt m Y a) * 𝔞 (cofactorAt m Y b) *
            (ZT.toZ Γ (numeratorOf (entry Y a)) * 𝔞 (denominatorOf (entry Y b))) := by
          rw [hDb]; ring
    _ = 𝔞 (cofactorAt m Y a) * 𝔞 (cofactorAt m Y b) *
            (ZT.toZ Γ (numeratorOf (entry Y b)) * 𝔞 (denominatorOf (entry Y a))) := by
          rw [cross]
    _ = 𝔞 D * (𝔞 (cofactorAt m Y b) * ZT.toZ Γ (numeratorOf (entry Y b))) := by
          rw [hDa]; ring

/-! ## Rational cyclic conjugation `X ↦ (c ↦ recode X_{(-c) mod m})` -/

private def cyclicConjugateBody : PTm 2 :=
  recode (entry (sndT (var 1)) (modSub (fstT (var 1)) zero (var 0)))

/-- Cyclic conjugation `[a] ↦ [-a mod m]` on packed rational vectors of width `m`. -/
def cyclicConjugate (m X : PTm n) : PTm n :=
  sequence cyclicConjugateBody m (pairT m X)

ipra_subst cyclicConjugate [subst_sequence, subst_pairT]

theorem cyclic_conjugate_at (m X c : PTm n) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] entry (cyclicConjugate m X) c ≐ recode (entry X (modSub m zero c)) := by
  refine (sequence_decode cyclicConjugateBody hc).eqTrans ?_
  ipra_eval [cyclicConjugateBody, subst_recode, subst_entry, subst_modSub]

theorem cyclic_conjugate_zero (m X : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] entry (cyclicConjugate m X) zero ≐ recode (entry X zero) := by
  have hm_pos := Common.pos_of_one_le hm
  have h0 : Γ ⊢[PRAAx] modSub m zero zero ≐ zero := by
    have e_add : Γ ⊢[PRAAx] rem (zero + zero) m ≐ rem zero m :=
      congrAp2 remF (add_zero zero) (.eqRefl m)
    exact (modSub_mod_left hm_pos zero zero).eqSymm.eqTrans
      ((congrAp2 remF (congrAdd e_add.eqSymm (.eqRefl _)) (.eqRefl m)).eqTrans
        (modSub_add_cancel hm_pos zero zero hm))
  exact (cyclic_conjugate_at m X zero hm).eqTrans
    (RationalDivision.recode_eq_of_rationalEq (rationalEq_of_eq (entry_congr (.eqRefl X) h0)))

theorem cyclic_conjugate_involutive_at (m X c : PTm n) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] entry (cyclicConjugate m (cyclicConjugate m X)) c ≐ recode (entry X c) := by
  have hm_pos := Common.pos_of_one_le (le_trans (Common.one_le_succ c) hc)
  let k := modSub m zero c
  have hsub_lt : Γ ⊢[PRAAx] lt k m := modSub_lt hm_pos zero c
  have hinv : Γ ⊢[PRAAx] modSub m zero k ≐ c := by
    have hrem : Γ ⊢[PRAAx] rem (k + c) m ≐ rem zero m :=
      (congrAp2 remF (add_comm k c) (.eqRefl m)).eqTrans (rem_add_modSub hm_pos zero c)
    exact (modSub_mod_left hm_pos zero k).eqSymm.eqTrans
      ((congrAp2 remF (congrAdd hrem.eqSymm (.eqRefl _)) (.eqRefl m)).eqTrans
        (modSub_add_cancel hm_pos k c hc))
  have h1 := cyclic_conjugate_at m (cyclicConjugate m X) c hc
  have h2 := cyclic_conjugate_at m X k hsub_lt
  have h3 : Γ ⊢[PRAAx] recode (recode (entry X (modSub m zero k))) ≐ recode (entry X c) :=
    (RationalNormalForm.normalize_fixed_point
      (recode (entry X (modSub m zero k)))
      (recode_guard (entry X (modSub m zero k)))).eqTrans
      (RationalDivision.recode_eq_of_rationalEq (rationalEq_of_eq (entry_congr (.eqRefl X) hinv)))
  exact h1.eqTrans ((RationalDivision.recode_eq_of_rationalEq (rationalEq_of_eq h2)).eqTrans h3)

#print axioms wellFormed_eq_of_represents
#print axioms normalize_congr_cross
#print axioms normalize_cancel_left
#print axioms rational_coordinate_comm
#print axioms cyclic_product_comm
#print axioms cyclic_coordinate_eq_conv
#print axioms cyclic_product_at_conv
#print axioms cyclic_product_represented
#print axioms vectorDenominator_pos
#print axioms vectorDenominator_eq_mul
#print axioms scaledNumeratorZB_val
#print axioms vector_entry_represents
#print axioms scaledNumerator_eq_of_rationalEq
#print axioms cyclic_conjugate_at
#print axioms cyclic_conjugate_zero
#print axioms cyclic_conjugate_involutive_at

end LeanProofs.IPRA.Algebra.FiniteAlgebra
