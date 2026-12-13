import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionRows

/-! Read a source entry by evaluating its original address. The correlation sum uses the same row index on both class copies. The translate changes only the class argument of the second packet. -/

set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point)
open SpreadTranslatedTable (translate)
open SpreadPacketAction (block byClass entry subst_entry read class_at)
open TerminalLatticeSample (packetProgram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seedValue (P : PTm 3) (r : PTm 2) (θ : PTm 1) (K y g j t : PTm n) :=
  entry (inst1 θ y) (inst3 P (inst2 r (quo t K) (pairT g y)) j y) (rem t K)
ipra_subst seedValue [quo,rem,subst_entry]

theorem seed_at (P : PTm 3) (r : PTm 2) (θ : PTm 1) (K M d y g t j : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K)
    (ht : Γ ⊢[PRAAx] lt t M) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (translate (packetProgram (byClass P r) θ) M d g y) t j ≐
      seedValue P r θ K y g j t := by
  refine (read (byClass P r) θ K M d y g t j key ht hj).eqTrans ?_
  unfold seedValue
  ipra_rw [class_at P r (quo t K) j g y] using [subst_entry]

def request (K y g i j : PTm n) := pairT K (pairT y (pairT g (pairT i j)))
ipra_subst request

def summand (P : PTm 3) (r : PTm 2) (θ : PTm 1) : PTm 2 :=
  let K := fstT (var 1)
  let y := fstT (sndT (var 1))
  let g := fstT (sndT (sndT (var 1)))
  let c := sndT (sndT (sndT (var 1)))
  qmul (point (seedValue P r θ K y zero (fstT c) (var 0))) (seedValue P r θ K y g (sndT c) (var 0))

theorem summand_at (P : PTm 3) (r : PTm 2) (θ : PTm 1) (K y g i j t : PTm n) :
    Γ ⊢[PRAAx] inst2 (summand P r θ) t (request K y g i j) ≐
      qmul (point (seedValue P r θ K y zero i t)) (seedValue P r θ K y g j t) := by
  change Γ ⊢[PRAAx] Syn.subst ![t,request K y g i j] (summand P r θ) ≐ _
  simp only [summand,subst_seedValue,subst_point,subst_qmul,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero]
  apply GaussianRationalSyntheticDivision.qmul_congr
  · apply GaussianRationalConjugation.point_congr
    ipra_eval [request,subst_seedValue]
  · ipra_eval [request,subst_seedValue]

#print axioms seed_at
#print axioms summand_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
