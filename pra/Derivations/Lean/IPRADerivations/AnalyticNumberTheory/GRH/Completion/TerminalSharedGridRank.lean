import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSharedGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNormNonzero

/-! Derive shared-grid nonvanishing, full global rank, and
determinant-only local basis tests from upper and lower sample bounds on
the common monic solver grid, eliminating symbolic inverse certificates
and separate rank checks in the corrected producer. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalFiniteLowerProduct (factorsLower)
open GaussianRationalFiniteUpperProduct (factorsBounded subst_factorsBounded)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalSeparatedDeflation (separation)
open GaussianScalarListedDiagonal (listBody)
open Primes (prime)
open RationalMonicEmbeddingDiagonal (sampledValues)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCrossScalar (ready shaped)
open TerminalGeneratorNorm (mesh)
open TerminalGramProducer (Rates)
open TerminalLocalHeight (Budget)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)

namespace TerminalSharedGridRank

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factors_bounded_mono (body : PTm 2) (N x A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hrad : Γ ⊢[PRAAx] le (A*D) (C*B))
    (h : Γ ⊢[PRAAx] factorsBounded body N x A B) :
    Γ ⊢[PRAAx] factorsBounded body N x C D := by
  unfold factorsBounded
  ipra_enter [hi] with [h] using [subst_factorsBounded]
  have read := h.allE (var 0)
  simp only [Fm.subst_imp,subst_lt,subst_bounded,subst_inst2,Syn.subst_var,
    Syn.inst_zero,Syn.subst_inst_shift] at read
  exact bounded_radius_mono _ _ _ _ _ (Order.shift_one_le hB).wk (Order.shift_one_le hD).wk
    (by simpa only [Fm.shift,subst_le,PTm.subst_mul,Syn.shift] using hrad.shift.wk)
    (read.impE hi)

theorem caps_upper_radius (U V K t : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] le ((U*unit t+K*V)*one) ((U+K*V)*(V*unit t)) := by
  have ht : Γ ⊢[PRAAx] le one (unit t) := unit_positive t
  have hVt := Common.one_le_mul _ _ hV ht
  have left : Γ ⊢[PRAAx] le (U*unit t) (U*(V*unit t)) :=
    le_congr (Common.mul_one_right _) (by ipra_ring) (mul_le_mul_left (U*unit t) hV)
  have right : Γ ⊢[PRAAx] le (K*V) (K*V*(V*unit t)) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (K*V) hVt)
  have e1 : Γ ⊢[PRAAx] U*unit t+K*V ≐ (U*unit t+K*V)*one := by ipra_ring
  have e2 : Γ ⊢[PRAAx] U*(V*unit t)+K*V*(V*unit t) ≐ (U+K*V)*(V*unit t) := by ipra_ring
  exact le_congr e1 e2 (le_trans (add_le_add_right _ left) (add_le_add_left _ right))

#print axioms factors_bounded_mono
#print axioms caps_upper_radius

end TerminalSharedGridRank

namespace TerminalCorrectedGram.Data

open TerminalSharedGridRank (caps_upper_radius factors_bounded_mono)

theorem nonzero_of_caps {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n) (X U V K J Q P t : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (shape : Γ ⊢[PRAAx] rowShape X a.degree zero)
    (hv : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le one J) (hq : Γ ⊢[PRAAx] le one Q)
    (gap : Γ ⊢[PRAAx] separation (a.sampleList (mesh P t)) J)
    (paid : Γ ⊢[PRAAx] le (a.allowanceAt X U V K J*pw Q a.degree) P)
    (caps : Γ ⊢[PRAAx] a.capsAt X U V K P t)
    (low : Γ ⊢[PRAAx] factorsLower listBody a.degree (sampledValues X a.degree (a.sampleList (mesh P t))) Q) :
    Γ ⊢[PRAAx] nonzero (norm a.F X a.degree) := by
  let S := mesh P t
  have hd : Γ ⊢[PRAAx] le one (GaussianCoefficientNameBounds.unit t) := unit_positive t
  have hS : Γ ⊢[PRAAx] le one S := le_trans hd (TerminalGeneratorNorm.enough P t)
  have upper : Γ ⊢[PRAAx] factorsBounded listBody a.degree
      (sampledValues X a.degree (a.sampleList S)) (U+K*V) one :=
    factors_bounded_mono _ _ _ _ _ _ _ (Common.one_le_mul _ _ hv hd) (le_refl one)
      (caps_upper_radius U V K t hv) caps
  have ltSucc : Γ ⊢[PRAAx] lt (a.allowanceAt X U V K J*pw Q a.degree) (succ P) :=
    Order.lt_succ_of_le paid
  have strict : Γ ⊢[PRAAx] lt (a.allowanceAt X U V K J*pw Q a.degree) S :=
    le_trans ltSucc (le_congr (Common.mul_one_right (succ P)) (.eqRefl _) (mul_le_mul_left (succ P) hd))
  exact a.nonzero_of_grid X (U+K*V) J Q S hm shape hS hj hq gap upper low strict

section SharedGrid

variable {Γ : List (Fm PTm 1)} (a : Data 1) (r : PTm 1) (z : Rates)

def nonzeroBudget (E J Qd Qg Qz : PTm 1) :=
  E +
  a.gapError (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) J * pw Qd a.degree +
  a.allowanceAt a.G z.gammaNum z.gammaDen zero J * pw Qg a.degree +
  a.allowanceAt a.Z z.volumeNum z.volumeDen zero J * pw Qz a.degree

def nonzeroFunded (J Qd Qg Qz P t : PTm 1) :=
  (le (a.clock a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) a.gramCost) t ⋏
   le (a.gapError (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) J * pw Qd a.degree) P) ⋏
  (le (a.clock a.G z.gammaNum z.gammaDen zero) t ⋏
   le (a.allowanceAt a.G z.gammaNum z.gammaDen zero J * pw Qg a.degree) P) ⋏
  (le (a.clock a.Z z.volumeNum z.volumeDen zero) t ⋏
   le (a.allowanceAt a.Z z.volumeNum z.volumeDen zero J * pw Qz a.degree) P)

def commonLower (Qd Qg Qz P t : PTm 1) :=
  let Z := a.sampleList (mesh P t)
  factorsLower listBody a.degree (sampledValues a.D a.degree Z) Qd ⋏
  factorsLower listBody a.degree (sampledValues a.G a.degree Z) Qg ⋏
  factorsLower listBody a.degree (sampledValues a.Z a.degree Z) Qz

theorem scheduledNonzero (E J Qd Qg Qz : PTm 1) :
    let P := a.nonzeroBudget r z E J Qd Qg Qz
    let t := a.commonClock r z
    Γ ⊢[PRAAx] le E (mesh P t) ⋏ a.nonzeroFunded r z J Qd Qg Qz P t := by
  refine .andI (TerminalGeneratorNorm.large _ _ _
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) (le_add_right _ _)))) ?_
  refine .andI (.andI (le_trans (le_add_right _ _) (le_add_right _ _)) ?_) ?_
  · exact le_trans (le_add_left _ _) (le_trans (le_add_right _ _) (le_add_right _ _))
  · exact .andI (.andI (le_trans (le_add_left _ _) (le_add_right _ _))
        (le_trans (le_add_left _ _) (le_add_right _ _))) (.andI (le_add_left _ _) (le_add_left _ _))

theorem funded_of_nonzeroFunded (J Qd Qg Qz P t : PTm 1)
    (hqd : Γ ⊢[PRAAx] le one Qd) (hqg : Γ ⊢[PRAAx] le one Qg) (hqz : Γ ⊢[PRAAx] le one Qz)
    (h : Γ ⊢[PRAAx] a.nonzeroFunded r z J Qd Qg Qz P t) :
    Γ ⊢[PRAAx] a.funded r z J P t := by
  dsimp only [nonzeroFunded] at h
  ipra_rcases h as ⟨⟨hd1,hd2⟩,⟨hg1,hg2⟩,⟨hz1,hz2⟩⟩
  have step (u Q : PTm 1) (hq : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le (u*pw Q a.degree) P) :
      Γ ⊢[PRAAx] le u P :=
    le_trans (le_congr (Common.mul_one_right u) (.eqRefl _)
      (mul_le_mul_left u (pw_one_le hq a.degree))) hp
  exact .andI (.andI hd1 (step _ Qd hqd hd2))
    (.andI (.andI hg1 (step _ Qg hqg hg2)) (.andI hz1 (step _ Qz hqz hz2)))

theorem full_of_grid (J Qd Qg Qz P t : PTm 1) (hm : Γ ⊢[PRAAx] le one a.degree)
    (pos : Γ ⊢[PRAAx] z.positive) (hj : Γ ⊢[PRAAx] le one J)
    (hqd : Γ ⊢[PRAAx] le one Qd) (hqg : Γ ⊢[PRAAx] le one Qg) (hqz : Γ ⊢[PRAAx] le one Qz)
    (gap : Γ ⊢[PRAAx] separation (a.sampleList (mesh P t)) J)
    (paid : Γ ⊢[PRAAx] a.nonzeroFunded r z J Qd Qg Qz P t)
    (caps : Γ ⊢[PRAAx] a.commonCaps r z P t)
    (low : Γ ⊢[PRAAx] a.commonLower Qd Qg Qz P t) :
    Γ ⊢[PRAAx] a.full r := by
  have shape := ready a.modulus a.degree a.pairing a.columnCount (a.entryDegree+a.entryDegree) hm
  dsimp only [nonzeroFunded] at paid
  dsimp only [commonCaps] at caps
  dsimp only [commonLower] at low
  ipra_rcases paid as ⟨⟨_cd,pd⟩,⟨_cg,pg⟩,⟨_cz,pz⟩⟩
  ipra_rcases caps as ⟨cd,cg,cz⟩
  ipra_rcases low as ⟨ld,lg,lz⟩
  exact a.full_of_factors r hm
    (a.nonzero_of_caps a.D (z.gramNum a.columnCount r) (z.gramDen a.columnCount r) a.gramCost
      J Qd P t hm shape.andE₂.andE₂ (z.gram_positive _ _ pos) hj hqd gap pd cd ld)
    (a.nonzero_of_caps a.G z.gammaNum z.gammaDen zero
      J Qg P t hm (shaped _ _) pos.andE₂.andE₂.andE₁ hj hqg gap pg cg lg)
    (a.nonzero_of_caps a.Z z.volumeNum z.volumeDen zero
      J Qz P t hm (shaped _ _) pos.andE₂.andE₂.andE₂ hj hqz gap pz cz lz)

theorem norms_and_full_of_grid (J Qd Qg Qz P t : PTm 1) (hm : Γ ⊢[PRAAx] le one a.degree)
    (pos : Γ ⊢[PRAAx] z.positive) (hj : Γ ⊢[PRAAx] le one J)
    (hqd : Γ ⊢[PRAAx] le one Qd) (hqg : Γ ⊢[PRAAx] le one Qg) (hqz : Γ ⊢[PRAAx] le one Qz)
    (gap : Γ ⊢[PRAAx] separation (a.sampleList (mesh P t)) J)
    (paid : Γ ⊢[PRAAx] a.nonzeroFunded r z J Qd Qg Qz P t)
    (caps : Γ ⊢[PRAAx] a.commonCaps r z P t)
    (low : Γ ⊢[PRAAx] a.commonLower Qd Qg Qz P t) :
    Γ ⊢[PRAAx] a.norms r z ⋏ a.full r :=
  .andI (a.norms_of_grid r z J P t hm pos hj gap (a.funded_of_nonzeroFunded r z J Qd Qg Qz P t hqd hqg hqz paid) caps)
    (a.full_of_grid r z J Qd Qg Qz P t hm pos hj hqd hqg hqz gap paid caps low)

#print axioms nonzero_of_caps
#print axioms full_of_grid
#print axioms norms_and_full_of_grid

end SharedGrid
end TerminalCorrectedGram.Data

namespace TerminalLocalSingleRank

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nonzeroTests (a E : ZB) (A m F : PTm 1) (B : PTm 2) (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    nonzero (determinant (inst2 B (var 0) z) (scalarAt m z)) ⋏
    TerminalLocalCells.priced a E F (var 0) (scalarAt m z) z
      (inst2 (TerminalLocalConjugation.program A m F B) (var 0) z))

theorem tests_of_nonzero (a E : ZB) (A m F : PTm 1) (B : PTm 2) (N x : PTm n)
    (h : Γ ⊢[PRAAx] nonzeroTests a E A m F B N x) :
    Γ ⊢[PRAAx] tests a E A m F B N x := by
  dsimp only [tests]
  ipra_enter [hi,hp]
  have row := (h.allOpen.wk.wk.impE hi).impE hp
  exact .andI (TerminalInverseRank.full_of_nonzero _ _ row.andE₁) row.andE₂

#print axioms tests_of_nonzero

end TerminalLocalSingleRank

namespace TerminalCorrectedProducer.Input

variable {Γ : List (Fm PTm 1)} (a : Input) (r : PTm 1) (s : SourceData) (b : Budget) (D : PTm 1)

def localNonzeroTests :=
  let z := a.chart r
  TerminalLocalSingleRank.nonzeroTests (copiesAt s r) z.charges z.A z.degree z.power z.basis (z.extent s) (var 0)

theorem localTests_of_nonzero (h : Γ ⊢[PRAAx] a.localNonzeroTests r s) :
    Γ ⊢[PRAAx] a.localTests r s :=
  TerminalLocalSingleRank.tests_of_nonzero _ _ _ _ _ _ _ _ h

theorem sizes_of_grid (z : Rates) (J Qd Qg Qz P t : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.field.degree) (hD : Γ ⊢[PRAAx] le one D)
    (pos : Γ ⊢[PRAAx] z.positive) (hj : Γ ⊢[PRAAx] le one J)
    (hqd : Γ ⊢[PRAAx] le one Qd) (hqg : Γ ⊢[PRAAx] le one Qg) (hqz : Γ ⊢[PRAAx] le one Qz)
    (gap : Γ ⊢[PRAAx] separation (a.field.sampleList (mesh P t)) J)
    (paid : Γ ⊢[PRAAx] a.field.nonzeroFunded r z J Qd Qg Qz P t)
    (caps : Γ ⊢[PRAAx] a.field.commonCaps r z P t)
    (low : Γ ⊢[PRAAx] a.field.commonLower Qd Qg Qz P t)
    (pay : Γ ⊢[PRAAx] a.affordable r b D z)
    (places : Γ ⊢[PRAAx] a.localTests r s) :
    Γ ⊢[PRAAx] (a.data r s b D).sizes r := by
  have nf := a.field.norms_and_full_of_grid r z J Qd Qg Qz P t hm pos hj hqd hqg hqz gap paid caps low
  have ns := nf.andE₁
  exact a.separate r s b D _ (z.gramNum a.field.columnCount r) (z.gramDen a.field.columnCount r)
    z.gammaNum z.gammaDen z.volumeNum z.volumeDen hm hD
    (a.field.inverse_of_rank r hm nf.andE₂) (z.gram_positive _ _ pos)
    pos.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂
    ns.andE₁ ns.andE₂.andE₁ ns.andE₂.andE₂ pay (a.finite_of_tests r s places)

theorem sizes_of_grid_nonzero (z : Rates) (J Qd Qg Qz P t : PTm 1)
    (hm : Γ ⊢[PRAAx] le one a.field.degree) (hD : Γ ⊢[PRAAx] le one D)
    (pos : Γ ⊢[PRAAx] z.positive) (hj : Γ ⊢[PRAAx] le one J)
    (hqd : Γ ⊢[PRAAx] le one Qd) (hqg : Γ ⊢[PRAAx] le one Qg) (hqz : Γ ⊢[PRAAx] le one Qz)
    (gap : Γ ⊢[PRAAx] separation (a.field.sampleList (mesh P t)) J)
    (paid : Γ ⊢[PRAAx] a.field.nonzeroFunded r z J Qd Qg Qz P t)
    (caps : Γ ⊢[PRAAx] a.field.commonCaps r z P t)
    (low : Γ ⊢[PRAAx] a.field.commonLower Qd Qg Qz P t)
    (pay : Γ ⊢[PRAAx] a.affordable r b D z)
    (places : Γ ⊢[PRAAx] a.localNonzeroTests r s) :
    Γ ⊢[PRAAx] (a.data r s b D).sizes r :=
  a.sizes_of_grid r s b D z J Qd Qg Qz P t hm hD pos hj hqd hqg hqz gap paid caps low pay
    (a.localTests_of_nonzero r s places)

#print axioms sizes_of_grid
#print axioms sizes_of_grid_nonzero

end TerminalCorrectedProducer.Input
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
