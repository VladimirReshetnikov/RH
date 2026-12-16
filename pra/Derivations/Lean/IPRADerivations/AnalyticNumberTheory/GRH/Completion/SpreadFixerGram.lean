import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueMarker
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveInteger
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueCount

/-! Restriction to a fixer preserves positive type. Tensor the
original column at g with the coordinate vector of its coset.
Weights outside the fixer then vanish without reindexing the group. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerGram

open_ipra
open FiniteGramEnergy (entry)
open SpreadPositiveGram (dot tensor tensor_dot products_at subst_data)
open SpreadResidueKernel (spike spike_at)
open SpreadResidueCount (restrict restrict_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basis (c : PTm 2) : ZB3 :=
  ⟨eqb (inst2 c (var 1) (var 2)) (var 0),zero⟩

theorem basis_at (c : PTm 2) (i g u : PTm n) :
    ZT.toZ Γ (entry (basis c) i g u) = Groth.ι (Q.mk Γ (eqb (inst2 c g u) i)) := by
  simp only [entry,basis,ZT.toZ,inst3,subst_eqb,subst_inst2,PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Q.mk_zero,map_zero,sub_zero]

private theorem spike_value (a b : PTm n) :
    ZT.toZ Γ ((ZB.ofNat spike).val a b) = Groth.ι (Q.mk Γ (eqb b a)) := by
  rw [ZB.toZ_val]
  simp only [ZB.ofNat,spike_at,show inst2 (zero : PTm 2) a b = zero by simp [inst2],
    Q.mk_zero,map_zero,sub_zero]

theorem coset_dot (c : PTm 2) (J g h u : PTm n)
    (hg : Γ ⊢[PRAAx] lt (inst2 c g u) J) :
    ZT.toZ Γ (dot (basis c) (basis c) J g h u u) =
      Groth.ι (Q.mk Γ (eqb (inst2 c h u) (inst2 c g u))) := by
  refine (SpreadResidueKernel.select _ (ZB.ofNat spike) _ _ (inst2 c h u) _ hg ?_).trans
    (spike_value _ _)
  ipra_enter [_hi] using [subst_data]
  apply ZT.derive
  rw [products_at,basis_at,basis_at,ZT.toZ_mul,ZT.toZ_ofNat,spike_value]

def labels (p f c : PTm 2) (G J g y u : PTm n) : Fm PTm n :=
  lt (inst2 c g u) J ⋏
    .all (lt (var 0) (Syn.shift G) ⟶
      eqb (inst2 c (var 0) (Syn.shift u)) (inst2 c (Syn.shift g) (Syn.shift u)) ≐
        inst2 f (inst2 p (var 0) (pairT (Syn.shift g) (Syn.shift y))) (Syn.shift u))

def cosets (p f c : PTm 2) (G J y u : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    labels p f c (Syn.shift G) (Syn.shift J) (var 0) (Syn.shift y) (Syn.shift u))

def payload (L x u : PTm n) := pairT L (pairT x u)

ipra_subst labels [Syn.subst_shift,Syn.shift_subst]
ipra_subst cosets [Syn.subst_shift,Syn.shift_subst]
ipra_subst payload

theorem masked (V : ZB3) (w p f c : PTm 2) (G L J g h x y u : PTm n)
    (hL : Γ ⊢[PRAAx] le one L)
    (e : Γ ⊢[PRAAx] cosets p f c G J y u)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G)
    (a : Γ ⊢[PRAAx] ZT.eq (dot V V L g h x x) (ZT.ofNat (inst2 w (inst2 p h (pairT g y)) y))) :
    let W := tensor V (basis c)
    let z := payload L x u
    Γ ⊢[PRAAx] ZT.eq (dot W W (J*L) g h z z)
      (ZT.ofNat (inst2 (restrict w f) (inst2 p h (pairT g y)) (pairT y u))) := by
  have b : Γ ⊢[PRAAx] labels p f c G J g y u := by
    ipra_elim e at g with [hg] using [cosets,subst_labels]
  have d : Γ ⊢[PRAAx] eqb (inst2 c h u) (inst2 c g u) ≐ inst2 f (inst2 p h (pairT g y)) u := by
    ipra_elim b.andE₂ at h with [hh]
  apply ZT.derive
  unfold payload
  rw [tensor_dot _ _ _ _ _ _ _ _ (Common.pos_of_one_le hL),coset_dot _ _ _ _ _ b.andE₁,
    ZT.toZ_eq a,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq d,natEq (restrict_at _ _ _ _ _),Q.mk_mul,map_mul,
    _root_.mul_comm]

#print axioms masked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerGram
