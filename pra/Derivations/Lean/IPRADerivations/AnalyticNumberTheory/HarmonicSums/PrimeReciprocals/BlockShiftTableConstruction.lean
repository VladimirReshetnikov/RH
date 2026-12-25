import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.BlockShiftKummerInjectivity

/-! # Explicit primitive-recursive construction of block-shift radical tables

Constructs the canonical degree-`N` block-shift operator `blockShiftMat X B N h s`
and multiplication table `blockShiftTable F B N h` (for arbitrary `N ≥ 1`, `h ≥ 1`,
base table `F`, and carry matrix `B`), eliminating the unspecified table `E`,
shift-table hypothesis `htab`, and well-formedness hypothesis `wf` from Waves 89–93:

1. **Section 1 (`WellFormedMatrixSumsAndBlockShiftOperator`)**:
   - `wellFormedRect_matSum` (unconditional well-formedness of `matSum`) and
     `wellFormedRect_congr_all`.
   - `blockShiftSummand`, `blockShiftMat`, `wellFormedRect_blockShiftMat`,
     `blockShiftMat_step`, and `blockShiftMat_shifts`.
2. **Section 2 (`CanonicalBlockShiftTable`)**:
   - `blockShiftEntryBody`, `blockShiftTable` (via `MasterCertificate.sequence`),
     `blockShiftTable_length`, `blockShiftTable_entry`.
   - `blockShiftTable_wellFormed` (unconditional in `F` and `B`),
     `blockShiftTable_isBlockShiftTable`, `blockShiftTable_isCommRatAlg`,
     `blockShiftTable_integerBasis`, `blockShiftTable_isRatField_of_base_kummer_twist`,
     `blockShiftTable_orderData_of_base_kummer_twist`, and `canonicalBlockShiftOrder`.
3. **Section 3 (`TableFreeKummerAndLagrangeOrbitLocking`)**:
   - `canonicalBlockShift_kummer_cyclicInclusion`,
     `canonicalBlockShift_kummer_eulerProjection`.
   - `blockShift_kummer_lagrange_orbit_locks_residueTag` (wiring Wave 90's 2-pair
     integral Lagrange filter into Wave 93's Kummer orbit locking to discharge `hlow`).
   - `canonicalBlockShift_kummer_lagrange_orbit_locks_residueTag` (eliminating `E`,
     `htab`, `wf`, the `(N * q.d)`-dimensional retraction `L`, and manual `hlow`).

Placed outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.RationalBlockAlgebraDeterminant (isRatField)
open LeanProofs.IPRA.Analysis.RationalBlockCarry (factor)
open LeanProofs.IPRA.Analysis.RationalBlockTriangular
  (matAdd matAdd_congr_matEq matAdd_zero_left matAdd_zero_right matMul_zero_left matMul_zero_right
   zeroMat subst_zeroMat)
open LeanProofs.IPRA.Analysis.RationalCyclicAction (freePowers integralCycle power)
open LeanProofs.IPRA.Analysis.RationalFirstBlock (block subst_block inclusion projection)
open LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection
  (matSum subst_matSum matSum_at matSum_zero matSum_succ)
open LeanProofs.IPRA.Analysis.RationalIntegralBlocks (integerBasis integerRect)
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Analysis.RationalLocalInversion (scaleMat)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
  (identityMat matEq subst_matEq matEq_of_eq matEq_refl matEq_symm matEq_trans matMul subst_matMul
   matMul_assoc matMul_congr_left matMul_congr_right matMul_id_right wellFormedRect
   subst_wellFormedRect wellFormedRect_intro wellFormed_congr)
open LeanProofs.IPRA.Analysis.RationalMatrixDistributivity (matMul_add_left)
open LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors (matSub)
open LeanProofs.IPRA.Analysis.RationalScalarDeterminantGaussianEmbedding (determinant)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm
  (algMul inRegAlg isCommRatAlg regRep stdCol)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation theory)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

-- ============================================================================
-- Section 1: Well-formed matrix sums and explicit block-shift operator
-- ============================================================================

section WellFormedMatrixSumsAndBlockShiftOperator

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem block_congr_idx_t (N h : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] block N h a ≐ block N h b :=
  RewriteTactics.eqCongrPairs_of_eq (block (var 1) (var 2) (var 0))
    ![⟨a, b, hab⟩, ⟨N, N, .eqRefl N⟩, ⟨h, h, .eqRefl h⟩]
    (by simp only [subst_block, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])
    (by simp only [subst_block, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons])

private theorem shiftTerm_congr_idx (X B N h s : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] a ≐ b) :
    let m := N * h
    Γ ⊢[PRAAx] matMul (block N h (rem (s + a) N)) (factor B X h (quo (s + a) N)) m h h ≐
      matMul (block N h (rem (s + b) N)) (factor B X h (quo (s + b) N)) m h h := by
  let tm : PTm 6 :=
    matMul (block (var 1) (var 2) (rem (var 3 + var 0) (var 1)))
      (factor (var 4) (var 5) (var 2) (quo (var 3 + var 0) (var 1)))
      (var 1 * var 2) (var 2) (var 2)
  exact RewriteTactics.eqCongrPairs_of_eq tm
    ![⟨a, b, hab⟩, ⟨N, N, .eqRefl N⟩, ⟨h, h, .eqRefl h⟩,
      ⟨s, s, .eqRefl s⟩, ⟨B, B, .eqRefl B⟩, ⟨X, X, .eqRefl X⟩]
    (by simp only [tm, subst_matMul, subst_block, RationalBlockCarry.subst_factor, quo, rem,
      subst_ap2, PTm.subst_add, PTm.subst_mul, Syn.subst_var, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]; rfl)
    (by simp only [tm, subst_matMul, subst_block, RationalBlockCarry.subst_factor, quo, rem,
      subst_ap2, PTm.subst_add, PTm.subst_mul, Syn.subst_var, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]; rfl)

private theorem matSum_mul_succ_t (F : PTm 2) (j y m B c : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matSum F (succ j) y m) B m m c)
      (matAdd (matMul (matSum F j y m) B m m c) (matMul (inst2 F j y) B m m c) m c) m c :=
  matEq_trans (matMul_congr_left (Γ := Γ) B m m c (matSum_succ F j y m))
    (matMul_add_left (Γ := Γ) (matSum F j y m) (inst2 F j y) B m m c)

/-- Every finite matrix sum `matSum F N y m` has unconditionally well-formed entries. -/
theorem wellFormedRect_matSum (F : PTm 2) (N y m : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (matSum F N y m) m m := by
  refine wellFormedRect_intro _ _ _ ?_
  let Γ₂ := lt (var 0) (Syn.shift (Syn.shift m)) :: lt (var 1) (Syn.shift (Syn.shift m)) ::
    Γ.map (Fm.shift ∘ Fm.shift)
  have hi : Γ₂ ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift m)) := Prf.hyp0.wk
  have hj : Γ₂ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift m)) := Prf.hyp0
  have hsh : Syn.shift (Syn.shift (matSum F N y m)) =
      matSum F (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift y)) (Syn.shift (Syn.shift m)) := by
    simp only [Syn.shift, subst_matSum]
  rw [hsh]
  exact wellFormed_congr
    (matSum_at (Γ := Γ₂) F (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift y))
      (Syn.shift (Syn.shift m)) (var 1) (var 0) hi hj)
    (RationalFiniteSum.sum_well_formed (RationalGreedySubspaceSelection.matSumCellBody F) _ _)

/-- Congruence of `wellFormedRect` under equality of matrix and dimensions. -/
theorem wellFormedRect_congr_all {A B M M' N N' : PTm n}
    (hAB : Γ ⊢[PRAAx] A ≐ B) (hM : Γ ⊢[PRAAx] M ≐ M') (hN : Γ ⊢[PRAAx] N ≐ N')
    (hw : Γ ⊢[PRAAx] wellFormedRect A M N) :
    Γ ⊢[PRAAx] wellFormedRect B M' N' := by
  ipra_rw [hAB, hM, hN] at hw using [subst_wellFormedRect]
  exact hw

/-- Summand `v ↦ (block N h ((s + v) mod N) · factor B X h ((s + v) / N)) · rowBlock N h v`. -/
def blockShiftSummand : PTm 2 :=
  let v := var 0
  let p := var 1
  let X := fstT p
  let B := fstT (sndT p)
  let N := fstT (sndT (sndT p))
  let h := fstT (sndT (sndT (sndT p)))
  let s := sndT (sndT (sndT (sndT p)))
  let m := N * h
  matMul (matMul (block N h (rem (s + v) N)) (factor B X h (quo (s + v) N)) m h h)
    (rowBlock N h v) m h m

private theorem inst2_blockShiftSummand (X B N h s v : PTm n) :
    Γ ⊢[PRAAx] inst2 blockShiftSummand v (pairT X (pairT B (pairT N (pairT h s)))) ≐
      matMul (matMul (block N h (rem (s + v) N)) (factor B X h (quo (s + v) N)) (N * h) h h)
        (rowBlock N h v) (N * h) h (N * h) := by
  simp only [inst2, blockShiftSummand, subst_matMul, subst_block, RationalBlockCarry.subst_factor, subst_rowBlock,
    quo, rem, subst_ap2, subst_fstT, subst_sndT, PTm.subst_add, PTm.subst_mul,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp using [subst_matMul, subst_block, RationalBlockCarry.subst_factor, subst_rowBlock, quo, rem, subst_ap2]

attribute [irreducible] blockShiftSummand

/-- Explicit `(N * h) × (N * h)` block-shift operator applying `X` with wrap carry `B`
and shift `s`. -/
def blockShiftMat (X B N h s : PTm n) : PTm n :=
  matSum blockShiftSummand N (pairT X (pairT B (pairT N (pairT h s)))) (N * h)

ipra_subst blockShiftMat [subst_matSum, subst_pairT]

/-- `blockShiftMat X B N h s` has unconditionally well-formed `(N * h) × (N * h)` entries. -/
theorem wellFormedRect_blockShiftMat (X B N h s : PTm n) :
    Γ ⊢[PRAAx] wellFormedRect (blockShiftMat X B N h s) (N * h) (N * h) :=
  wellFormedRect_matSum blockShiftSummand N _ (N * h)

private theorem blockShiftMat_partial {X B N h s u : PTm n} (k : PTm n)
    (hu : Γ ⊢[PRAAx] lt u N) :
    let m := N * h
    let p := pairT X (pairT B (pairT N (pairT h s)))
    Γ ⊢[PRAAx] le k N ⟶
      ((le k u ⟶ matEq (matMul (matSum blockShiftSummand k p m) (block N h u) m m h)
          (zeroMat m h) m h) ⋏
       (lt u k ⟶ matEq (matMul (matSum blockShiftSummand k p m) (block N h u) m m h)
          (matMul (block N h (rem (s + u) N)) (factor B X h (quo (s + u) N)) m h h) m h)) := by
  intro m p
  dsimp only [m, p]
  ipra_binduct k using [subst_le, subst_lt, subst_matEq, subst_matMul, subst_matSum,
    subst_block, RationalBlockCarry.subst_factor, subst_zeroMat, subst_pairT, quo, rem, subst_ap2,
    PTm.subst_add, PTm.subst_mul, ConciseIPRA.PTm.subst_zero]
  · refine .impI ?_
    have hz : Γ ⊢[PRAAx] matEq
        (matMul (matSum blockShiftSummand zero (pairT X (pairT B (pairT N (pairT h s)))) (N * h))
          (block N h u) (N * h) (N * h) h)
        (zeroMat (N * h) h) (N * h) h :=
      matEq_trans (matMul_congr_left (Γ := Γ) (block N h u) (N * h) (N * h) h
          (matSum_zero blockShiftSummand _ (N * h)))
        (matMul_zero_left (Γ := Γ) (N * h) (N * h) h (block N h u))
    exact .andI (.impI hz.wk.wk) (.impI (lt_zero_absurd _ Prf.hyp0))
  · ipra_step [ih] with [hu] using [subst_le, subst_lt, subst_matEq, subst_matMul, subst_matSum,
      subst_block, RationalBlockCarry.subst_factor, subst_zeroMat, subst_pairT, quo, rem, subst_ap2,
      PTm.subst_add, PTm.subst_mul, ConciseIPRA.PTm.subst_zero]
    ipra_enter [hsk] with [ih, hu] using [subst_le, subst_lt, subst_matEq, subst_matMul, subst_matSum,
      subst_block, RationalBlockCarry.subst_factor, subst_zeroMat, subst_pairT, quo, rem, subst_ap2,
      PTm.subst_add, PTm.subst_mul, ConciseIPRA.PTm.subst_zero]
    ipra_scope j sh Δ
    let X' := sh X; let B' := sh B; let N' := sh N; let h' := sh h; let s' := sh s
    let u' := sh u; let m' := N' * h'
    let p' := pairT X' (pairT B' (pairT N' (pairT h' s')))
    let Bu := block N' h' u'
    let T (v : PTm (n + 1)) := matMul (block N' h' (rem (s' + v) N')) (factor B' X' h' (quo (s' + v) N')) m' h' h'
    have hjN : Δ ⊢[PRAAx] lt j N' := hsk
    have hih := ih.impE (le_of_lt hjN)
    have hstep := matSum_mul_succ_t (Γ := Δ) blockShiftSummand j p' m' Bu h'
    have hterm : Δ ⊢[PRAAx] matEq (matMul (inst2 blockShiftSummand j p') Bu m' m' h')
        (matMul (T j) (matMul (rowBlock N' h' j) Bu h' m' h') m' h' h') m' h' :=
      matEq_trans (matMul_congr_left (Γ := Δ) Bu m' m' h'
          (matEq_of_eq (inst2_blockShiftSummand X' B' N' h' s' j)))
        (matMul_assoc (Γ := Δ) (T j) (rowBlock N' h' j) Bu m' h' m' h')
    refine .andI ?_ ?_
    · refine .impI ?_
      let Γ₁ := le (succ j) u' :: Δ
      have hge : Γ₁ ⊢[PRAAx] le (succ j) u' := Prf.hyp0
      have hne : Γ₁ ⊢[PRAAx] neg (j ≐ u') := Common.ne_of_lt hge
      have hkill : Γ₁ ⊢[PRAAx] matEq (matMul (inst2 blockShiftSummand j p') Bu m' m' h')
          (zeroMat m' h') m' h' :=
        ipra_chain matEq_trans [
          hterm.wk,
          matMul_congr_right (T j) m' h' h' (rowBlock_block_ne hjN.wk hu.wk hne (.eqRefl m')),
          matMul_zero_right m' h' h' (T j)]
      exact ipra_chain matEq_trans [
        hstep.wk,
        matAdd_congr_matEq (hih.wk.andE₁.impE (le_of_lt hge)) hkill,
        matAdd_zero_right _ m' h']
    · refine .impI ?_
      let Γ₁ := lt u' (succ j) :: Δ
      have hult : Γ₁ ⊢[PRAAx] lt u' (succ j) := Prf.hyp0
      have hstep1 := hstep.wk (ψ := lt u' (succ j))
      have hterm1 := hterm.wk (ψ := lt u' (succ j))
      have hih1 := hih.wk (ψ := lt u' (succ j))
      have hjN1 := hjN.wk (ψ := lt u' (succ j))
      have hu1 := hu.wk (ψ := lt u' (succ j))
      ipra_cases lt_succ_cases hult as [hlt, heq] with [hih1, hjN1, hu1, hstep1, hterm1]
      · have hne : _ ⊢[PRAAx] neg (j ≐ u') := Order.ne_symm (Common.ne_of_lt hlt)
        have hkill : _ ⊢[PRAAx] matEq (matMul (inst2 blockShiftSummand j p') Bu m' m' h')
            (zeroMat m' h') m' h' :=
          ipra_chain matEq_trans [
            hterm1,
            matMul_congr_right (T j) m' h' h' (rowBlock_block_ne hjN1 hu1 hne (.eqRefl m')),
            matMul_zero_right m' h' h' (T j)]
        exact ipra_chain matEq_trans [
          hstep1,
          matAdd_congr_matEq (hih1.andE₂.impE hlt) hkill,
          matAdd_zero_right _ m' h']
      · have hB : _ ⊢[PRAAx] matEq Bu (block N' h' j) m' h' :=
          matEq_of_eq (block_congr_idx_t N' h' heq)
        have hT_eq : _ ⊢[PRAAx] matEq (T j) (T u') m' h' :=
          matEq_of_eq (shiftTerm_congr_idx X' B' N' h' s' heq.eqSymm)
        have hterm_eq : _ ⊢[PRAAx] matEq (matMul (inst2 blockShiftSummand j p') Bu m' m' h')
            (T u') m' h' :=
          ipra_chain matEq_trans [
            hterm1,
            matMul_congr_right (T j) m' h' h'
              (matEq_trans (matMul_congr_right (rowBlock N' h' j) h' m' h' hB)
                (rowBlock_block_eq hjN1 (.eqRefl m'))),
            matMul_id_right (T j) m' h',
            hT_eq]
        exact ipra_chain matEq_trans [
          hstep1,
          matAdd_congr_matEq (hih1.andE₁.impE (le_congr (.eqRefl j) heq.eqSymm (le_refl j))) hterm_eq,
          matAdd_zero_left _ m' h']

/-- `blockShiftMat X B N h s` satisfies `RationalBlockShift.step` on every block `u < N`. -/
theorem blockShiftMat_step {X B N h d s u : PTm n}
    (hu : Γ ⊢[PRAAx] lt u N) (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] RationalBlockShift.step (blockShiftMat X B N h s) X B N h d s u := by
  have h1 : Γ ⊢[PRAAx] RationalBlockShift.step (blockShiftMat X B N h s) X B N h (N * h) s u :=
    ((blockShiftMat_partial (X := X) (B := B) (N := N) (h := h) (s := s) (u := u) N hu).impE
      (le_refl N)).andE₂.impE hu
  ipra_rw [dim.eqSymm] at h1 using [RationalBlockShift.subst_step, subst_blockShiftMat]
  exact h1

attribute [irreducible] blockShiftMat

/-- `blockShiftMat X B N h s` satisfies `RationalBlockShift.shifts` for any `d ≐ N * h`. -/
theorem blockShiftMat_shifts {X B N h d s : PTm n} (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] RationalBlockShift.shifts (blockShiftMat X B N h s) X B N h d s := by
  unfold RationalBlockShift.shifts
  refine .allI (.impI ?_)
  have hdim' : List.map Fm.shift Γ ⊢[PRAAx] Syn.shift d ≐ Syn.shift N * Syn.shift h := by
    have t := dim.shift; unfold Fm.shift at t; rw [Fm.subst_eq, PTm.subst_mul] at t; exact t
  have hu : (lt (var 0) (Syn.shift N) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift N) := Prf.hyp0
  have hres := blockShiftMat_step (X := Syn.shift X) (B := Syn.shift B)
    (N := Syn.shift N) (h := Syn.shift h) (d := Syn.shift d) (s := Syn.shift s) hu hdim'.wk
  rw [show Syn.shift (blockShiftMat X B N h s) =
        blockShiftMat (Syn.shift X) (Syn.shift B) (Syn.shift N) (Syn.shift h) (Syn.shift s) by
        simp only [Syn.shift, subst_blockShiftMat]]
  exact hres

end WellFormedMatrixSumsAndBlockShiftOperator

-- ============================================================================
-- Section 2: Canonical block-shift multiplication table
-- ============================================================================

section CanonicalBlockShiftTable

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Entry builder `j ↦ blockShiftMat (entry F (j mod h)) B N h (j / h)`. -/
def blockShiftEntryBody : PTm 2 :=
  let j := var 0
  let p := var 1
  let F := fstT p
  let B := fstT (sndT p)
  let N := fstT (sndT (sndT p))
  let h := sndT (sndT (sndT p))
  blockShiftMat (entry F (rem j h)) B N h (quo j h)

private theorem inst2_blockShiftEntryBody (F B N h j : PTm n) :
    Γ ⊢[PRAAx] inst2 blockShiftEntryBody j (pairT F (pairT B (pairT N h))) ≐
      blockShiftMat (entry F (rem j h)) B N h (quo j h) := by
  simp only [inst2, blockShiftEntryBody, subst_blockShiftMat, subst_entry, quo, rem,
    subst_ap2, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_pair_simp using [subst_blockShiftMat, subst_entry, quo, rem, subst_ap2]

attribute [irreducible] blockShiftEntryBody

/-- Canonical primitive-recursive multiplication table of degree `N * h` for the
block-shift radical extension of `(F, h)` by carry matrix `B` and degree `N`. -/
def blockShiftTable (F B N h : PTm n) : PTm n :=
  sequence blockShiftEntryBody (N * h) (pairT F (pairT B (pairT N h)))

ipra_subst blockShiftTable [subst_sequence, subst_pairT, PTm.subst_mul]

/-- The stored length of `blockShiftTable F B N h` is `N * h`. -/
theorem blockShiftTable_length (F B N h : PTm n) :
    Γ ⊢[PRAAx] fstT (blockShiftTable F B N h) ≐ N * h :=
  sequence_length blockShiftEntryBody (N * h) _

/-- Decoding entry `j < N * h` of `blockShiftTable F B N h`. -/
theorem blockShiftTable_entry {F B N h j : PTm n} (hj : Γ ⊢[PRAAx] lt j (N * h)) :
    Γ ⊢[PRAAx] entry (blockShiftTable F B N h) j ≐
      blockShiftMat (entry F (rem j h)) B N h (quo j h) :=
  (sequence_decode blockShiftEntryBody hj).eqTrans (inst2_blockShiftEntryBody F B N h j)

attribute [irreducible] blockShiftTable

/-- Every entry `j < d` (`d ≐ N * h`) of `blockShiftTable F B N h` is unconditionally
`wellFormedRect _ d d`. -/
theorem blockShiftTable_wellFormed {F B N h d : PTm n} (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      wellFormedRect (entry (Syn.shift (blockShiftTable F B N h)) (var 0))
        (Syn.shift d) (Syn.shift d)) := by
  refine .allI (.impI ?_)
  let Γ₁ := lt (var 0) (Syn.shift d) :: List.map Fm.shift Γ
  have hj : Γ₁ ⊢[PRAAx] lt (var 0) (Syn.shift d) := Prf.hyp0
  have hdim' : Γ₁ ⊢[PRAAx] Syn.shift d ≐ Syn.shift N * Syn.shift h := by
    have t := dim.shift.wk (ψ := lt (var 0) (Syn.shift d))
    unfold Fm.shift at t; rw [Fm.subst_eq, PTm.subst_mul] at t; exact t
  have hj' : Γ₁ ⊢[PRAAx] lt (var 0) (Syn.shift N * Syn.shift h) :=
    le_congr (.eqRefl (succ (var 0))) hdim' hj
  have hent := blockShiftTable_entry (F := Syn.shift F) (B := Syn.shift B)
    (N := Syn.shift N) (h := Syn.shift h) hj'
  have hwf := wellFormedRect_blockShiftMat (Γ := Γ₁)
    (entry (Syn.shift F) (rem (var 0) (Syn.shift h)))
    (Syn.shift B) (Syn.shift N) (Syn.shift h) (quo (var 0) (Syn.shift h))
  rw [show Syn.shift (blockShiftTable F B N h) =
        blockShiftTable (Syn.shift F) (Syn.shift B) (Syn.shift N) (Syn.shift h) by
        simp only [Syn.shift, subst_blockShiftTable]]
  exact wellFormedRect_congr_all hent.eqSymm hdim'.eqSymm hdim'.eqSymm hwf

/-- `blockShiftTable F B N h` unconditionally satisfies `isBlockShiftTable`. -/
theorem blockShiftTable_isBlockShiftTable {F B N h d : PTm n} (dim : Γ ⊢[PRAAx] d ≐ N * h) :
    Γ ⊢[PRAAx] isBlockShiftTable (blockShiftTable F B N h) F B N h d := by
  unfold isBlockShiftTable
  refine .allI (.impI ?_)
  let Γ₁ := lt (var 0) (Syn.shift d) :: List.map Fm.shift Γ
  have hj : Γ₁ ⊢[PRAAx] lt (var 0) (Syn.shift d) := Prf.hyp0
  have hdim' : Γ₁ ⊢[PRAAx] Syn.shift d ≐ Syn.shift N * Syn.shift h := by
    have t := dim.shift.wk (ψ := lt (var 0) (Syn.shift d))
    unfold Fm.shift at t; rw [Fm.subst_eq, PTm.subst_mul] at t; exact t
  have hj' : Γ₁ ⊢[PRAAx] lt (var 0) (Syn.shift N * Syn.shift h) :=
    le_congr (.eqRefl (succ (var 0))) hdim' hj
  have hent := blockShiftTable_entry (F := Syn.shift F) (B := Syn.shift B)
    (N := Syn.shift N) (h := Syn.shift h) hj'
  have hsh := blockShiftMat_shifts (X := entry (Syn.shift F) (rem (var 0) (Syn.shift h)))
    (B := Syn.shift B) (N := Syn.shift N) (h := Syn.shift h)
    (d := Syn.shift d) (s := quo (var 0) (Syn.shift h)) hdim'
  rw [show Syn.shift (blockShiftTable F B N h) =
        blockShiftTable (Syn.shift F) (Syn.shift B) (Syn.shift N) (Syn.shift h) by
        simp only [Syn.shift, subst_blockShiftTable]]
  ipra_rw [hent.eqSymm] at hsh using [RationalBlockShift.subst_shifts]
  exact hsh

/-- Table-free commutative rational algebra structure for `blockShiftTable F B N h`. -/
theorem blockShiftTable_isCommRatAlg {F B N h d : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B) :
    Γ ⊢[PRAAx] isCommRatAlg (blockShiftTable F B N h) (stdCol d zero) d :=
  blockShift_isCommRatAlg commF hN hh dim (blockShiftTable_isBlockShiftTable dim) hB

/-- Table-free and `wf`-free basis integrality for `blockShiftTable F B N h`. -/
theorem blockShiftTable_integerBasis {F B N h d : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (iF : Γ ⊢[PRAAx] integerBasis F h)
    (iB : Γ ⊢[PRAAx] integerRect B h h) :
    Γ ⊢[PRAAx] integerBasis (blockShiftTable F B N h) d :=
  blockShift_integerBasis hN hh dim (blockShiftTable_isBlockShiftTable dim) iF iB
    (blockShiftTable_wellFormed dim)

/-- Table-free `isRatField` for `blockShiftTable F B N h` from a base-element Kummer twist. -/
theorem blockShiftTable_isRatField_of_base_kummer_twist
    {F B N h d Ω aΩ r J₀ L₀ ω Sig u₀ : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hB_det : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B h))
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (hroot : Γ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h)
    (hfree : Γ ⊢[PRAAx] freePowers (regRep F h u₀) h N)
    (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hSigω : Γ ⊢[PRAAx] matEq (matMul Sig (regRep Ω r ω) r r r)
      (matMul (matMul (regRep Ω r ω) (regRep Ω r (matMul J₀ u₀ r h one)) r r r) Sig r r r) r r) :
    Γ ⊢[PRAAx] isRatField (blockShiftTable F B N h) (stdCol d zero) d :=
  blockShift_isRatField_of_base_kummer_twist commF fldΩ hN hh dim
    (blockShiftTable_isBlockShiftTable dim) hB hB_det hbase hroot hfree left₀ hSig₀ hSigω

/-- Table-free and `wf`-free `orderData` for `blockShiftTable F B N h` from a
base-element Kummer twist. -/
theorem blockShiftTable_orderData_of_base_kummer_twist
    {F B N h d Ω aΩ r J₀ L₀ ω Sig u₀ : PTm n}
    (commF : Γ ⊢[PRAAx] isCommRatAlg F (stdCol h zero) h)
    (fldΩ : Γ ⊢[PRAAx] isRatField Ω aΩ r)
    (hN : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (dim : Γ ⊢[PRAAx] d ≐ N * h)
    (hB : Γ ⊢[PRAAx] inRegAlg F (stdCol h zero) h B)
    (hB_det : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B h))
    (iF : Γ ⊢[PRAAx] integerBasis F h)
    (iB : Γ ⊢[PRAAx] integerRect B h h)
    (hbase : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift F) (var 0)) (Syn.shift r) (Syn.shift h) (Syn.shift h))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift h) (var 0)) (Syn.shift r) (Syn.shift h) one))
          (Syn.shift J₀) (Syn.shift r) (Syn.shift r) (Syn.shift h))
        (Syn.shift r) (Syn.shift h)))
    (hroot : Γ ⊢[PRAAx] matEq
      (matMul (power (regRep Ω r ω) r N) J₀ r r h)
      (matMul J₀ B r h h) r h)
    (hfree : Γ ⊢[PRAAx] freePowers (regRep F h u₀) h N)
    (left₀ : Γ ⊢[PRAAx] matEq (matMul L₀ J₀ h r h) (identityMat h) h h)
    (hSig₀ : Γ ⊢[PRAAx] matEq (matMul Sig J₀ r r h) J₀ r h)
    (hSigω : Γ ⊢[PRAAx] matEq (matMul Sig (regRep Ω r ω) r r r)
      (matMul (matMul (regRep Ω r ω) (regRep Ω r (matMul J₀ u₀ r h one)) r r r) Sig r r r) r r) :
    Γ ⊢[PRAAx] orderData (blockShiftTable F B N h) (stdCol d zero) d
      (basisBound (blockShiftTable F B N h) d) :=
  blockShift_orderData_of_base_kummer_twist commF fldΩ hN hh dim
    (blockShiftTable_isBlockShiftTable dim) hB hB_det iF iB
    (blockShiftTable_wellFormed dim) hbase hroot hfree left₀ hSig₀ hSigω

/-- Canonical `OrderProgram` built directly from `(F, B, N, h)`. -/
def canonicalBlockShiftOrder (F B N h : PTm 1) : OrderProgram :=
  blockShiftOrderProgram (blockShiftTable F B N h) (N * h)

end CanonicalBlockShiftTable

-- ============================================================================
-- Section 3: Table-free Kummer inclusions and Lagrange-wired orbit locking
-- ============================================================================

section TableFreeKummerAndLagrangeOrbitLocking

private theorem commAlg_stdCol_of_unit_t {n : ℕ} {Γ : List (Fm PTm n)} {E e d : PTm n}
    (h0 : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (huq : Γ ⊢[PRAAx] matEq e (stdCol d zero) d one) :
    Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d := by
  refine RationalCommutingBasis.algebra (.allI (.impI ?_)) h0.andE₂
  have h0' := h0.shift; unfold Fm.shift at h0'
  rw [RationalStarAlgebraTraceForm.subst_isCommRatAlg] at h0'
  have huq' : List.map Fm.shift Γ ⊢[PRAAx]
      matEq (Syn.shift e) (Syn.shift (stdCol d zero)) (Syn.shift d) one := by
    have h := huq.shift; unfold Fm.shift at h
    rw [subst_matEq, InductTactics.subst_one] at h; exact h
  have hi : (lt (var 0) (Syn.shift d) :: List.map Fm.shift Γ) ⊢[PRAAx]
      lt (var 0) (Syn.shift d) := Prf.hyp0
  have hat := RationalStarAlgebraTraceForm.isRatAlg_rightUnit_at h0'.andE₁.wk hi
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm huq'.wk)) hat

/-- Table-free, `wf`-free, and retraction-free `CyclicInclusion` for
`canonicalBlockShiftOrder q.E B N q.d`. -/
theorem canonicalBlockShift_kummer_cyclicInclusion
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {B N Ω aΩ r_a J₀ L₀ ω Sig u₀ : PTm 1}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x) :
    let p := canonicalBlockShiftOrder q.E B N q.d
    let U := regRep q.E q.d u₀
    CyclicInclusion M x p q (blockPowerAction U N q.d) (projection N q.d) (inclusion N q.d) N := by
  have htab : isBlockShiftTable (blockShiftTable q.E B N q.d) q.E B N q.d (N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_isBlockShiftTable (.eqRefl (N * q.d)))
  have wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      wellFormedRect (entry (Syn.shift (blockShiftTable q.E B N q.d)) (var 0))
        (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_wellFormed (.eqRefl (N * q.d)))
  exact blockShift_kummer_cyclicInclusion ord_q fldΩ hN unit_q htab hB hB_det iB hcyc wf
    hbase hroot left₀ hSig₀ hSigω

/-- Table-free, `wf`-free, and retraction-free `EulerProjection` for
`canonicalBlockShiftOrder q.E B N q.d`. -/
theorem canonicalBlockShift_kummer_eulerProjection
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {B N Ω aΩ r_a J₀ L₀ ω Sig u₀ k_q r B₀ : PTm 1} {F₀ : PTm 2}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T m : PTm 1},
      let p := canonicalBlockShiftOrder q.E B N q.d
      PrimeKernel M x p.enlarged.E p.enlarged.d m T →
      prime m ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T m ≐ m) ∈ theory M x →
      le (two + B₀) m ∈ theory M x →
      (gcd r m ≐ one) ∈ theory M x ∧ (inst2 F₀ m (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x) :
    let p := canonicalBlockShiftOrder q.E B N q.d
    let U := regRep q.E q.d u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    q.EulerProjection p M x F G
      ((q.enlarged.tagImage F G).productTag k_q F)
      ((q.enlarged.tagImage F G).productTag k_q G) B₀ N := by
  have htab : isBlockShiftTable (blockShiftTable q.E B N q.d) q.E B N q.d (N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_isBlockShiftTable (.eqRefl (N * q.d)))
  have wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      wellFormedRect (entry (Syn.shift (blockShiftTable q.E B N q.d)) (var 0))
        (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_wellFormed (.eqRefl (N * q.d)))
  exact blockShift_kummer_eulerProjection ord_q fldΩ hN unit_q htab hB hB_det iB hcyc wf
    hbase hroot left₀ hSig₀ hSigω pres_q t hr htag_one

/-- Kummer-twisted orbit locking wired directly to Wave 90's 2-pair integral Lagrange
filter (discharging `hlow : N ≤ (maximalCyclicQuotient ...).card` automatically). -/
theorem blockShift_kummer_lagrange_orbit_locks_residueTag
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {E B N Ω aΩ r_a J₀ L₀ ω Sig u₀ α₁ α₂ γ₁ γ₂ m_r β J B_r H T k_q r B₀ a b : PTm 1}
    {V₁ V₂ F₀ : PTm 2}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (htab : isBlockShiftTable E q.E B N q.d (N * q.d) ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      wellFormedRect (entry (Syn.shift E) (var 0)) (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x)
    (iα₁ : integerRect α₁ (N * q.d) one ∈ theory M x)
    (iα₂ : integerRect α₂ (N * q.d) one ∈ theory M x)
    (iγ₁ : integerRect γ₁ (N * q.d) one ∈ theory M x)
    (iγ₂ : integerRect γ₂ (N * q.d) one ∈ theory M x)
    (hcomb : let p := blockShiftOrderProgram E (N * q.d)
      matEq (matAdd
        (algMul p.E p.d γ₁ (lagrangeProd p.E p.e (blockPowerAction (regRep q.E q.d u₀) N q.d) p.d α₁ (pred N)))
        (algMul p.E p.d γ₂ (lagrangeProd p.E p.e (blockPowerAction (regRep q.E q.d u₀) N q.d) p.d α₂ (pred N)))
        p.d one) p.e p.d one ∈ theory M x)
    (dim2 : (N * q.d ≐ two * (N * m_r)) ∈ theory M x)
    (count : le two (N * m_r) ∈ theory M x)
    (b_r : le one B_r ∈ theory M x)
    (j_r : le one J ∈ theory M x)
    (live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x)
    (base : let p := blockShiftOrderProgram E (N * q.d)
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      ∀ k, lt k m_r ∈ theory M x → GaussianRowTest M x p.enlarged
        (inst2 V₁ k (var 0)) (inst2 V₂ k (var 0)) Q (J * Q) (Q * B_r))
    (trace : let p := blockShiftOrderProgram E (N * q.d)
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let I := inclusion N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      let G := (PlaceRows.orbit V₁ V₂ S' p.d).matrix p.d m_r
      RationalEmbeddedLength.entries (matSub (scaleMat (natCode Q) β one q.d)
        (matMul (RationalSignedTranspose.evenPrefix G p.d m_r)
          (RationalCosetCode.factorMatrix p.basis I p.d q.d) one p.d q.d)
        one q.d) one q.d H ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T_p m_p : PTm 1},
      let p := blockShiftOrderProgram E (N * q.d)
      PrimeKernel M x p.enlarged.E p.enlarged.d m_p T_p →
      prime m_p ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T_p m_p ≐ m_p) ∈ theory M x →
      le (two + B₀) m_p ∈ theory M x →
      (gcd r m_p ≐ one) ∈ theory M x ∧ (inst2 F₀ m_p (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : q.enlarged.Active M x a) (hb : q.enlarged.Active M x b) :
    let p := blockShiftOrderProgram E (N * q.d)
    let U := regRep q.E q.d u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  intro p U k_p ν W F G
  have hh : le one q.d ∈ theory M x := ipra_fact [ord_q] => ord_q.andE₂.andE₂.andE₂.andE₂
  have commF : isCommRatAlg q.E (stdCol q.d zero) q.d ∈ theory M x :=
    ipra_fact [ord_q, unit_q] => commAlg_stdCol_of_unit_t ord_q.andE₁.andE₁ unit_q
  have hB' : inRegAlg q.E (stdCol q.d zero) q.d B ∈ theory M x :=
    ipra_fact [hB, unit_q] =>
      matEq_trans hB (RationalStarAlgebraTraceForm.regRep_congr_matEq
        (matMul_congr_right B q.d q.d one unit_q))
  have hfree : freePowers U q.d N ∈ theory M x := ipra_fact [hcyc] => hcyc.andE₂.andE₂.andE₂
  have iF : integerBasis q.E q.d ∈ theory M x := ipra_fact [ord_q] => ord_q.andE₂.andE₁
  have ord_p : orderData p.E p.e p.d p.D ∈ theory M x :=
    ipra_fact [commF, fldΩ, hN, hh, htab, hB', hB_det, iF, iB, wf, hbase, hroot, hfree, left₀, hSig₀, hSigω] =>
      blockShift_orderData_of_base_kummer_twist commF fldΩ hN hh (.eqRefl (N * q.d))
        htab hB' hB_det iF iB wf hbase hroot hfree left₀ hSig₀ hSigω
  have dim : (p.d ≐ N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (.eqRefl (N * q.d))
  have unit_p : matEq p.e (stdCol p.d zero) p.d one ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (RationalMatrixAlgebra.matEq_refl _ _ _)
  have hcard : ((maximalCyclicQuotient p q (blockPowerAction U N q.d) (projection N q.d) N).card ≐ N) ∈ theory M x :=
    blockShift_maximalCyclicQuotient_card_eq_of_two_lagrange
      ord_p ord_q hN dim unit_p unit_q htab hB hcyc iα₁ iα₂ iγ₁ iγ₂ hcomb
      dim2 count b_r j_r live base trace
  have hlow : le N (maximalCyclicQuotient p q (blockPowerAction U N q.d) (projection N q.d) N).card ∈ theory M x :=
    ipra_fact [hcard] => le_congr (.eqRefl N) hcard.eqSymm (le_refl N)
  exact blockShift_kummer_orbit_locks_residueTag ord_q fldΩ hN unit_q htab hB hB_det iB hcyc wf
    hbase hroot left₀ hSig₀ hSigω hlow pres_q t hr htag_one ha hb

/-- End-to-end table-free, `wf`-free, retraction-free, and `hlow`-free orbit locking
for `canonicalBlockShiftOrder q.E B N q.d` via Kummer twisting and a 2-pair integral
Lagrange separability witness. -/
theorem canonicalBlockShift_kummer_lagrange_orbit_locks_residueTag
    {M : PRAModel} {x : M.V} {q : OrderProgram}
    {B N Ω aΩ r_a J₀ L₀ ω Sig u₀ α₁ α₂ γ₁ γ₂ m_r β J B_r H T k_q r B₀ a b : PTm 1}
    {V₁ V₂ F₀ : PTm 2}
    (ord_q : orderData q.E q.e q.d q.D ∈ theory M x)
    (fldΩ : isRatField Ω aΩ r_a ∈ theory M x)
    (hN : le one N ∈ theory M x)
    (unit_q : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (hB : inRegAlg q.E q.e q.d B ∈ theory M x)
    (hB_det : RationalPrimeValuation.nonzero (determinant B q.d) ∈ theory M x)
    (iB : integerRect B q.d q.d ∈ theory M x)
    (hcyc : integralCycle q.E q.e (regRep q.E q.d u₀) q.d N ∈ theory M x)
    (hbase : Fm.all (lt (var 0) (Syn.shift q.d) ⟶
      matEq (matMul (Syn.shift J₀) (entry (Syn.shift q.E) (var 0)) (Syn.shift r_a) (Syn.shift q.d) (Syn.shift q.d))
        (matMul (regRep (Syn.shift Ω) (Syn.shift r_a)
          (matMul (Syn.shift J₀) (stdCol (Syn.shift q.d) (var 0)) (Syn.shift r_a) (Syn.shift q.d) one))
          (Syn.shift J₀) (Syn.shift r_a) (Syn.shift r_a) (Syn.shift q.d))
        (Syn.shift r_a) (Syn.shift q.d)) ∈ theory M x)
    (hroot : matEq (matMul (power (regRep Ω r_a ω) r_a N) J₀ r_a r_a q.d)
      (matMul J₀ B r_a q.d q.d) r_a q.d ∈ theory M x)
    (left₀ : matEq (matMul L₀ J₀ q.d r_a q.d) (identityMat q.d) q.d q.d ∈ theory M x)
    (hSig₀ : matEq (matMul Sig J₀ r_a r_a q.d) J₀ r_a q.d ∈ theory M x)
    (hSigω : matEq (matMul Sig (regRep Ω r_a ω) r_a r_a r_a)
      (matMul (matMul (regRep Ω r_a ω) (regRep Ω r_a (matMul J₀ u₀ r_a q.d one)) r_a r_a r_a) Sig r_a r_a r_a)
      r_a r_a ∈ theory M x)
    (iα₁ : integerRect α₁ (N * q.d) one ∈ theory M x)
    (iα₂ : integerRect α₂ (N * q.d) one ∈ theory M x)
    (iγ₁ : integerRect γ₁ (N * q.d) one ∈ theory M x)
    (iγ₂ : integerRect γ₂ (N * q.d) one ∈ theory M x)
    (hcomb : let p := canonicalBlockShiftOrder q.E B N q.d
      matEq (matAdd
        (algMul p.E p.d γ₁ (lagrangeProd p.E p.e (blockPowerAction (regRep q.E q.d u₀) N q.d) p.d α₁ (pred N)))
        (algMul p.E p.d γ₂ (lagrangeProd p.E p.e (blockPowerAction (regRep q.E q.d u₀) N q.d) p.d α₂ (pred N)))
        p.d one) p.e p.d one ∈ theory M x)
    (dim2 : (N * q.d ≐ two * (N * m_r)) ∈ theory M x)
    (count : le two (N * m_r) ∈ theory M x)
    (b_r : le one B_r ∈ theory M x)
    (j_r : le one J ∈ theory M x)
    (live : neg (matEq (matMul β q.e one q.d one) (zeroMat one one) one one) ∈ theory M x)
    (base : let p := canonicalBlockShiftOrder q.E B N q.d
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      ∀ k, lt k m_r ∈ theory M x → GaussianRowTest M x p.enlarged
        (inst2 V₁ k (var 0)) (inst2 V₂ k (var 0)) Q (J * Q) (Q * B_r))
    (trace : let p := canonicalBlockShiftOrder q.E B N q.d
      let S := blockPowerAction (regRep q.E q.d u₀) N q.d
      let I := inclusion N q.d
      let S' := transportMatrix p p S
      let D := p.d * orbitHeightBound S' p.d N
      let J' := two * J * D
      let B' := two * B_r * D * D
      let W := relativeTrace p q S (projection N q.d) N
      let τ := matMul β W one q.d p.d
      let F := q.d * (H * succ (RationalEntryHeight.height W q.d p.d))
      let Z := p.d * (F * p.enlarged.D) + (N * m_r) * B'
      let t := pairingThreshold p.enlarged (RationalFunctionalPairing.form p.enlarged.E p.d τ) J' Z T
      let s := PeakPlan.choose p.enlarged (N * m_r) J' B' t
      let Q := s.Q (N * m_r) B'
      let G := (PlaceRows.orbit V₁ V₂ S' p.d).matrix p.d m_r
      RationalEmbeddedLength.entries (matSub (scaleMat (natCode Q) β one q.d)
        (matMul (RationalSignedTranspose.evenPrefix G p.d m_r)
          (RationalCosetCode.factorMatrix p.basis I p.d q.d) one p.d q.d)
        one q.d) one q.d H ∈ theory M x)
    (pres_q : ClassPresentations M x q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q)
    (t : NormTag M x q.enlarged.E q.enlarged.d r F₀)
    (hr : dvd r k_q ∈ theory M x)
    (htag_one : ∀ {T_p m_p : PTm 1},
      let p := canonicalBlockShiftOrder q.E B N q.d
      PrimeKernel M x p.enlarged.E p.enlarged.d m_p T_p →
      prime m_p ∈ theory M x →
      (kernelDegree p.enlarged.E (identityMat p.enlarged.d) p.enlarged.d T_p m_p ≐ m_p) ∈ theory M x →
      le (two + B₀) m_p ∈ theory M x →
      (gcd r m_p ≐ one) ∈ theory M x ∧ (inst2 F₀ m_p (var 0) ≐ inst2 F₀ one (var 0)) ∈ theory M x)
    (ha : q.enlarged.Active M x a) (hb : q.enlarged.Active M x b) :
    let p := canonicalBlockShiftOrder q.E B N q.d
    let U := regRep q.E q.d u₀
    let k_p := classDenominator p.d p.enlarged.D
    let ν := cyclicReader p q (transportMatrix p p (blockPowerAction U N q.d)) (projection N q.d) N
    let W := normReader p.enlarged q.enlarged ν N k_p
    let F := classResidueTag q.enlarged.E q.enlarged.e q.enlarged.d q.enlarged.D k_q F₀
    let G := orbitReader p.enlarged q.enlarged W k_q
    (((q.enlarged.tagImage F G).label a ≐ (q.enlarged.tagImage F G).label b) ∈ theory M x ↔
      ((orbitQuotient p.enlarged q.enlarged W k_q).label a ≐
       (orbitQuotient p.enlarged q.enlarged W k_q).label b) ∈ theory M x) ∧
    ((inst2 G a (var 0) ≐ inst2 G b (var 0)) ∈ theory M x →
      (inst2 F a (var 0) ≐ inst2 F b (var 0)) ∈ theory M x) := by
  have htab : isBlockShiftTable (blockShiftTable q.E B N q.d) q.E B N q.d (N * q.d) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_isBlockShiftTable (.eqRefl (N * q.d)))
  have wf : Fm.all (lt (var 0) (Syn.shift (N * q.d)) ⟶
      wellFormedRect (entry (Syn.shift (blockShiftTable q.E B N q.d)) (var 0))
        (Syn.shift (N * q.d)) (Syn.shift (N * q.d))) ∈ theory M x :=
    of_derivation (M := M) (x := x) .nil (blockShiftTable_wellFormed (.eqRefl (N * q.d)))
  exact blockShift_kummer_lagrange_orbit_locks_residueTag ord_q fldΩ hN unit_q htab hB hB_det iB
    hcyc wf hbase hroot left₀ hSig₀ hSigω iα₁ iα₂ iγ₁ iγ₂ hcomb dim2 count b_r j_r live base trace
    pres_q t hr htag_one ha hb

end TableFreeKummerAndLagrangeOrbitLocking

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
