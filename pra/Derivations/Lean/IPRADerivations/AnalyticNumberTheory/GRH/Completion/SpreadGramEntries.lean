import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.FiniteGramEnergy
import IPRADerivations.Core.SubstCommand
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-! Cleared complex coordinates for the second moment. The pair index
enumerates two rows (or, after transposition, two columns). The real
and imaginary entries represent `z * conj w`. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramEntries

open_ipra
open FiniteGramEnergy (entry gram gram_product_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Real and imaginary integer numerators with one external scale. -/
structure Coordinates where
  re : ZB3
  im : ZB3

def atIndex (f : ZB3) (dual : Bool) (i j x : PTm n) : ZT n :=
  if dual then entry f j i x else entry f i j x

def product (imag : Bool) (a b c d : ZT n) : ZT n :=
  if imag then b*c-a*d else a*c+b*d

def dotCell (A : Coordinates) (dual imag : Bool) (i k j x : PTm n) : ZT n :=
  product imag (atIndex A.re dual i j x) (atIndex A.im dual i j x)
    (atIndex A.re dual k j x) (atIndex A.im dual k j x)

private def cell (A : Coordinates) (dual imag : Bool) : ZT 3 :=
  dotCell A dual imag (rem (var 0) (fstT (var 2))) (quo (var 0) (fstT (var 2)))
    (var 1) (sndT (var 2))

def channel (A : Coordinates) (dual imag : Bool) : ZB3 :=
  ⟨(cell A dual imag).pos,(cell A dual imag).neg⟩

theorem subst_index {m : ℕ} (σ : Fin n → PTm m) (f : ZB3) (dual : Bool) (i j x : PTm n) :
    (atIndex f dual i j x).subst σ =
      atIndex f dual (Syn.subst σ i) (Syn.subst σ j) (Syn.subst σ x) := by
  cases dual <;> simp [atIndex,entry,ZT.subst]

theorem subst_product {m : ℕ} (σ : Fin n → PTm m) (imag : Bool) (a b c d : ZT n) :
    (product imag a b c d).subst σ =
      product imag (a.subst σ) (b.subst σ) (c.subst σ) (d.subst σ) := by
  cases imag <;> simp [product]

ipra_subst dotCell [subst_product,subst_index]

theorem channel_at (A : Coordinates) (dual imag : Bool) (u j L x : PTm n) :
    ZT.toZ Γ (entry (channel A dual imag) u j (pairT L x)) =
      ZT.toZ Γ (dotCell A dual imag (rem u L) (quo u L) j x) := by
  change ZT.toZ Γ ((cell A dual imag).subst ![u,j,pairT L x]) = _
  simp only [cell,subst_dotCell,subst_ap2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  apply ZT.toZ_eq
  ipra_rw [fst_pair L x,snd_pair L x] using [ZT.subst_eq,subst_dotCell]
  exact ZT.derive rfl

theorem gram_at (A : Coordinates) (dual imag : Bool) (u w L N x : PTm n) :
    ZT.toZ Γ (entry (gram (channel A dual imag)) u w (pairT N (pairT L x))) =
      ZT.toZ Γ (dotCell A dual imag (rem u L) (quo u L) (rem w N) x) *
      ZT.toZ Γ (dotCell A dual imag (rem u L) (quo u L) (quo w N) x) := by
  have h := gram_product_at (Γ := Γ) (channel A dual imag) u w N (pairT L x)
  have eq : ZT.toZ Γ (entry (gram (channel A dual imag)) u w (pairT N (pairT L x))) =
      ZT.toZ Γ (entry (channel A dual imag) u (rem w N) (pairT L x) *
        entry (channel A dual imag) u (quo w N) (pairT L x)) :=
    congrArg₂ (· - ·) (natEq h.andE₁) (natEq h.andE₂)
  rw [eq,ZT.toZ_mul,channel_at,channel_at]

/-- Switching which pair of indices is summed first preserves each
real part of the product of four matrix entries. -/
theorem rectangle (A : Coordinates) (u w L N x : PTm n) :
    ZT.toZ Γ (entry (gram (channel A false false)) u w (pairT N (pairT L x))) +
    ZT.toZ Γ (entry (gram (channel A false true)) u w (pairT N (pairT L x))) =
    ZT.toZ Γ (entry (gram (channel A true false)) w u (pairT L (pairT N x))) +
    ZT.toZ Γ (entry (gram (channel A true true)) w u (pairT L (pairT N x))) := by
  simp only [gram_at,dotCell,atIndex,product,Bool.false_eq_true,if_false,if_true,
    ZT.toZ_mul,ZT.toZ_add,ZT.toZ_sub]
  ring

#print axioms rectangle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramEntries
