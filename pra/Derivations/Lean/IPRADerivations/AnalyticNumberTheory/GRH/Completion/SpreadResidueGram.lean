import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueWave
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveGram

/-! Gram entries of two families indexed by the same finite group.
The label programs X and Y are the orbits in the two vector spaces.
The second family is evaluated against the residue pairing D. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueGram

open_ipra
open FiniteGramEnergy (entry)
open SpreadPositiveGram (dot products products_at data subst_data)
open SpreadResidueKernel (Profile marker wave value subst_value represents test range balance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def element (P : Profile) (X : PTm 2) : ZT 3 :=
  value P (fstT (var 2)) (var 0) (inst2 X (var 1) (sndT (var 2)))

def family (P : Profile) (X : PTm 2) : ZB3 := ⟨(element P X).pos,(element P X).neg⟩

theorem family_at (P : Profile) (X : PTm 2) (i g q u : PTm n) :
    ZT.toZ Γ (entry (family P X) i g (pairT q u)) =
      ZT.toZ Γ (value P q i (inst2 X g u)) := by
  change ZT.toZ Γ ((element P X).subst ![i,g,pairT q u]) = _
  simp only [element,subst_value,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  apply ZT.toZ_eq
  ipra_rw [fst_pair q u,snd_pair q u] using [ZT.subst_eq,subst_value]
  exact ZT.derive rfl

theorem reads (P W : Profile) (X Y : PTm 2) (N q g h u : PTm n) :
    Γ ⊢[PRAAx] represents (products (family P X) (family W Y)) P W N q
      (inst2 X g u) (inst2 Y h u) (data g h (pairT q u) (pairT q u)) := by
  unfold represents
  ipra_enter [_hi] using [subst_data]
  apply ZT.derive
  rw [products_at,family_at,family_at,ZT.toZ_mul]

theorem axis (X : PTm 2) (N q g h u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] lt (inst2 X g u) N) :
    let A := family marker X
    ZT.toZ Γ (dot A A (N*q) g h (pairT q u) (pairT q u)) =
      Groth.ι (Q.mk Γ q)*(Groth.ι (Q.mk Γ q)-1)*
        Groth.ι (Q.mk Γ (eqb (inst2 X h u) (inst2 X g u))) :=
  SpreadResidueKernel.diagonal _ _ _ _ _ _ hg hq (reads marker marker X X N q g h u)

theorem mixed (D X Y : PTm 2) (N q g h u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] lt (inst2 X g u) N)
    (hh : Γ ⊢[PRAAx] range (wave D) N q (inst2 Y h u)) :
    ZT.toZ Γ (dot (family marker X) (family (wave D) Y) (N*q) g h (pairT q u) (pairT q u)) =
      Groth.ι (Q.mk Γ q)*ZT.toZ Γ (test q zero (inst2 D (inst2 X g u) (inst2 Y h u))) :=
  SpreadResidueKernel.mixed D _ _ _ _ _ _ hg hq hh (reads marker (wave D) X Y N q g h u)

theorem dual (D Y : PTm 2) (N q g h u : PTm n)
    (hg : Γ ⊢[PRAAx] range (wave D) N q (inst2 Y g u))
    (hh : Γ ⊢[PRAAx] range (wave D) N q (inst2 Y h u))
    (e : Γ ⊢[PRAAx] balance D N q (inst2 Y g u) (inst2 Y h u)) :
    let B := family (wave D) Y
    ZT.toZ Γ (dot B B (N*q) g h (pairT q u) (pairT q u)) =
      Groth.ι (Q.mk Γ q)*(Groth.ι (Q.mk Γ q)-1)*Groth.ι (Q.mk Γ N)*
        Groth.ι (Q.mk Γ (eqb (inst2 Y h u) (inst2 Y g u))) :=
  SpreadResidueKernel.orthogonal D _ _ _ _ _ _ hg hh e (reads (wave D) (wave D) Y Y N q g h u)

#print axioms mixed
#print axioms dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueGram
