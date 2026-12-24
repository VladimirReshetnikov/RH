import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueHybrid
import IPRADerivations.Foundations.WordZipReindex

/-! # Count a residue grid and interpolate between two grids

The program F reads a word in base Lq. Each digit is obtained
by pairing a coarse digit in base L with one offset in base q.
Read the stage as data so a single program counts every hybrid. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open WordZip (params)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reader (F : PTm 2) : PTm 2 :=
  let p := fstT (sndT (var 1))
  let w := WordZip.join (fstT (fstT p)) (sndT (fstT p)) (sndT p) (var 0) (fstT (var 1))
  inst2 F w (sndT (sndT (var 1)))

def count (F : PTm 2) (L q d r y : PTm n) :=
  ap2 (sumF (reader F)) (pw L d) (pairT r (pairT (params L q d) y))

def data (L q d r s y : PTm n) :=
  pairT (pairT r s) (pairT (params L q d) y)

def stage (F : PTm 2) : PTm 2 :=
  let z := sndT (var 1)
  let q := sndT (fstT (fstT (sndT z)))
  let t := hybrid q (fstT (fstT z)) (sndT (fstT z)) (fstT (var 1))
  inst2 (reader F) (var 0) (pairT t (sndT z))

theorem reader_at (F : PTm 2) (L q d r w y : PTm n) :
    Γ ⊢[PRAAx] inst2 (reader F) w (pairT r (pairT (params L q d) y)) ≐
      inst2 F (WordZip.join L q d w r) y := by
  unfold params
  ipra_eval! [reader,subst_inst2,WordZip.subst_join]

theorem stage_at (F : PTm 2) (L q d r s a w y : PTm n) :
    Γ ⊢[PRAAx] inst2 (stage F) w (pairT a (data L q d r s y)) ≐
      inst2 (reader F) w (pairT (hybrid q r s a) (pairT (params L q d) y)) := by
  unfold stage data params
  generalize reader F = g
  ipra_eval! [subst_inst2,subst_hybrid]

theorem stage_count (F : PTm 2) (L q d r s a y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (stage F)) (pw L d) (pairT a (data L q d r s y)) ≐
      count F L q d (hybrid q r s a) y := by
  refine sum_congr_bounded _ _ _ _ _ (.allImpI ?_)
  simp only [data,Syn.shift,subst_pairT,WordZip.subst_params,subst_hybrid]
  exact stage_at _ _ _ _ _ _ _ _ _

#print axioms reader_at
#print axioms stage_at
#print axioms stage_count

end LeanProofs.IPRA.Analysis.ResidueGrid
