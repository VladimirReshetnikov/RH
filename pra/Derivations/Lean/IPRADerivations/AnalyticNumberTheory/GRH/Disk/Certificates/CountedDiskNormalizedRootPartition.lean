import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFilteredProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeCount
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeFactorization
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorSchedule
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics

/-! The weak counted-circle test partitions an actual normalized root
packet and its linear product, with each occurrence kept once. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskNormalizedRootPartition

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bounded_reflection bit_zero_iff)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (normSq)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskBlaschkeFactorization (linearBody linearProduct linear_at)
open CountedDiskMercatorFactor (outsideCut outside_of_not_inside)
open CountedDiskMercatorSchedule (outsideRoots)
open GaussianRationalBlockSums (selected_body_at)
open GaussianRationalFilteredProduct (selectedPrefix complement complement_entry partition_product)
open GaussianRationalFiniteProduct (product_index_congr product_congr_bounded)
open GaussianRationalHorner (canonical canonical_congr qmul)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_iff qsub_canonical)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (canonicalCoefficients subst_canonicalCoefficients qmul_congr qsub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def insideTest : BFm 1 :=
  .le ((num 15*num 15)*normSq (rawGaussian (var 0)))
    ((num 14*num 14)*(rawDen (var 0)*rawDen (var 0)))

def insideBit (u : PTm n) : PTm n := bit insideTest ![u]

private theorem inside_iff (u : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (bounded u (num 14) (num 15)) ((LeanProofs.IPRA.Foundations.BoundedSyntax.formula insideTest).subst ![u]) := by
  simpa only [le, insideTest, BFm.le, LeanProofs.IPRA.Foundations.BoundedSyntax.formula, Fm.subst_eq, PTm.subst_monus,
    ConciseIPRA.PTm.subst_zero, PTm.subst_mul, PTm.subst_num, Syn.subst_var,
    Matrix.cons_val_zero, GaussianRationalL1.subst_rawDen, GaussianRationalL1.subst_rawGaussian,
    ComplexLogarithmRemainder.subst_normSq] using
    (bounded_iff u (rawGaussian u) (rawDen u) (num 14) (num 15)
      (raw_den_positive u) (Common.one_le_succ (num 14)) (raw_represents u))

theorem inside_bit_one (u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (insideBit u ≐ one) (bounded u (num 14) (num 15)) :=
  (bounded_reflection _ _).iffTrans (inside_iff u).iffSymm

theorem inside_bit_zero (u : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (insideBit u ≐ zero) (neg (bounded u (num 14) (num 15))) := by
  have e := bit_zero_iff (Γ := Γ) insideTest ![u]
  have c := inside_iff (Γ := Γ) u
  exact Prf.iffI (.impI (.impI (e.wk.wk.iffMp Prf.hyp1 |>.impE (c.wk.wk.iffMp Prf.hyp0))))
    (.impI (e.wk.iffMpr (.impI (Prf.hyp1.impE (c.wk.wk.iffMpr Prf.hyp0)))))

def mask : PTm 2 := insideBit (entry (var 1) (var 0))

theorem mask_entry (R i : PTm n) : inst2 mask i R = insideBit (entry R i) := by
  rw [mask, insideBit]
  unfold inst2
  rw [bit_subst]
  congr 1
  funext j
  fin_cases j
  change Syn.subst ![i,R] (entry (var 1) (var 0)) = entry R i
  simp only [subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

def listBody (K : PTm 2) : PTm 2 :=
  entry (var 1) (sel K (var 0) (length (var 1)) (var 1))

def filtered (K : PTm 2) (R : PTm n) : PTm n :=
  sequence (listBody K) (rank K (length R) R) R

def selected (R : PTm n) : PTm n := filtered mask R
def outward (R : PTm n) : PTm n := filtered (complement mask) R

ipra_subst filtered [rank]
ipra_subst selected
ipra_subst outward

theorem filtered_length (K : PTm 2) (R : PTm n) :
    Γ ⊢[PRAAx] length (filtered K R) ≐ rank K (length R) R :=
  sequence_length _ _ _

private theorem list_body_at (K : PTm 2) (R i : PTm n) :
    inst2 (listBody K) i R = entry R (sel K i (length R) R) := by
  simp only [listBody, inst2, subst_entry, LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
    LeanProofs.IPRA.Foundations.FilteredEnumerationCode.subst_sel, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem filtered_entry (K : PTm 2) (R i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length (filtered K R))) :
    Γ ⊢[PRAAx] entry (filtered K R) i ≐ entry R (sel K i (length R) R) := by
  simpa only [filtered, list_body_at] using
    (sequence_decode (listBody K) (x := R) (lt_congr (.eqRefl _) (filtered_length _ _) hi))

private theorem entry_canonical (R i : PTm n) (h : Γ ⊢[PRAAx] canonicalCoefficients R)
    (hi : Γ ⊢[PRAAx] lt i (length R)) : Γ ⊢[PRAAx] canonical (entry R i) := by
  ipra_elim h at i with [hi] using [canonicalCoefficients]

theorem filtered_canonical (K : PTm 2) (R : PTm n) (h : Γ ⊢[PRAAx] canonicalCoefficients R) :
    Γ ⊢[PRAAx] canonicalCoefficients (filtered K R) := by
  ipra_enter [hi] with [h] using [subst_canonicalCoefficients]
  have hs := sel_spec K (lt_congr (.eqRefl _) (filtered_length K _) hi)
  exact canonical_congr (filtered_entry K _ _ hi) (entry_canonical _ _ h hs.andE₁)

private theorem selected_inside (R i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length (selected R))) :
    Γ ⊢[PRAAx] bounded (entry (selected R) i) (num 14) (num 15) := by
  let u := entry R (sel mask i (length R) R)
  have hn := (sel_spec mask (lt_congr (.eqRefl _) (filtered_length mask R) hi)).andE₂.andE₁
  rw [mask_entry] at hn
  ipra_rcases LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases insideTest ![u] as hz | h1 with [hn]
  · exact .botE _ (.impE hn hz)
  · exact bound_congr (filtered_entry mask R i hi).eqSymm.wk (.eqRefl _) (.eqRefl _) ((inside_bit_one u).iffMp h1)

theorem selected_radii (R : PTm n) (h : Γ ⊢[PRAAx] canonicalCoefficients R) :
    Γ ⊢[PRAAx] rootRadii (selected R) (length (selected R)) := by
  ipra_enter [hi] with [h] using [subst_canonicalCoefficients, selected, rootRadii]
  exact Prf.andI (entry_canonical _ _ (filtered_canonical mask _ h) hi) (selected_inside _ _ hi)

theorem outward_radii (R : PTm n) : Γ ⊢[PRAAx] outsideRoots (outward R) := by
  ipra_enter [hi] using [outsideRoots]
  let S := Syn.shift R
  let i : PTm (n+1) := var 0
  let u := entry S (sel (complement mask) i (length S) S)
  have hn := (sel_spec (complement mask) (lt_congr (.eqRefl _) (filtered_length (complement mask) S) hi)).andE₂.andE₁
  rw [complement_entry, mask_entry] at hn
  have hz : (lt (var 0) (length (outward S)) :: Γ.map Fm.shift) ⊢[PRAAx] insideBit u ≐ zero := by
    ipra_rcases LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases insideTest ![u] as h0 | h1 with [hn]
    · exact h0
    · have hne : _ ⊢[PRAAx] neg (insideBit u ≐ zero) := .impI (succ_ne_zero' _ (h1.wk.eqSymm.eqTrans Prf.hyp0))
      exact .botE _ (hn.impE (eqb_of_ne hne))
  have cut := outside_of_not_inside u ((inside_bit_zero u).iffMp hz)
  have eq := filtered_entry (complement mask) S i hi
  have h := Prf.eqSubst (outsideCut (var 0) : Fm PTm 1) ![u] ![entry (outward S) i]
    (fun ⟨0, _⟩ => eq.eqSymm) (by simpa [outsideCut, S, i, Syn.shift] using cut)
  simpa [outsideCut, S, i, Syn.shift] using h

private theorem selected_linear (K : PTm 2) (R z : PTm n) :
    Γ ⊢[PRAAx] selectedPrefix K linearBody (length R) R (pairT R z) (length R) ≐
      linearProduct (filtered K R) (length (filtered K R)) z := by
  let U := filtered K R
  refine (product_index_congr _ (filtered_length K R).eqSymm (.eqRefl _)).eqTrans
    (product_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hj] using [U, subst_pairT]
  rw [← GaussianRationalBlockSums.selected_entry]
  exact ((selected_body_at K linearBody (length (Syn.shift R)) (Syn.shift R)
      (pairT (Syn.shift R) (Syn.shift z)) (var 0)).eqTrans
    (linear_at (Syn.shift R) (Syn.shift z) (sel K (var 0) (length (Syn.shift R)) (Syn.shift R)))).eqTrans
    ((linear_at (filtered K (Syn.shift R)) (Syn.shift z) (var 0)).eqTrans
      (qsub_congr (.eqRefl _) (filtered_entry K (Syn.shift R) (var 0) hj))).eqSymm

theorem linear_partition (R z : PTm n) :
    Γ ⊢[PRAAx] linearProduct R (length R) z ≐
      qmul (linearProduct (selected R) (length (selected R)) z)
        (linearProduct (outward R) (length (outward R)) z) := by
  have rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (length R)) ⟶
      canonical (inst2 linearBody (var 0) (Syn.shift (pairT R z)))) := by
    ipra_enter [hi] using [subst_pairT]
    exact canonical_congr (linear_at (Syn.shift R) (Syn.shift z) (var 0)) (qsub_canonical _ _)
  exact (partition_product mask linearBody (length R) R (pairT R z) rows).eqTrans
    (qmul_congr (selected_linear mask R z) (selected_linear (complement mask) R z))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskNormalizedRootPartition
