import IPRADerivations.Algebra.DividedPowers.TableRingEquiv
import IPRADerivations.Algebra.DividedPowers.TableScalars
import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span

/-! # Exactness passes from coefficient packets to table rings

Let `f` be a coefficient homomorphism from the packet of `c` to the packet of
`b`. Two laws on coefficient vectors make it a quotient by one element `g`:

* a section `σ`: `f (σ v) = 1·v` for every vector `v` of the target
  (`coeffLeftInverse σ f`);
* a kernel cofactor `κ`: if `f v = 0` then `1·v = g · κ v`
  (`coeffKernelLaw`), together with `f g = 0`.

Then the induced homomorphism of the rings of divided-power tables is onto
(`coefficientMap_section`, `coefficientMap_surjective`), its kernel is the
principal ideal of the constant `g` (`coefficientMap_kernel`,
`coefficientMap_ker_eq_span`), and the target ring is the quotient
(`coefficientQuotientEquiv`). The cofactor of a table is computed entry by
entry from the cofactor on vectors.

The reduction of the modulus of a monic packet is one instance (`g = Q·1`);
the residue map of a ramified tower packet is another (`g = X^I`). -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- If `f v = 0` then `1·v = g · κ v`, for every vector `v` of the source packet. -/
def coeffKernelLaw (f κ : PTm 2) (q F R S Q' F' g x z : PTm n) :=
  Fm.all ((inst2 f (var 0) (Syn.shift x) ≐ coeffZero (Syn.shift Q') (Syn.shift F')) ⟶
    (coeffScale (Syn.shift q) (Syn.shift F) one (var 0) ≐
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift g)
        (inst2 κ (var 0) (Syn.shift z))))
omit [Coefficients] in
ipra_subst coeffKernelLaw [subst_inst2,subst_coeffZero,subst_coeffScale,subst_coeffMul,
  Syn.subst_shift,Syn.shift_subst]

theorem coeff_kernel_at {f κ : PTm 2} {q F R S Q' F' g x z : PTm n}
    (h : Γ ⊢[PRAAx] coeffKernelLaw f κ q F R S Q' F' g x z) (v : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f v x ≐ coeffZero Q' F') :
    Γ ⊢[PRAAx] coeffScale q F one v ≐ coeffMul q F R S g (inst2 κ v z) := by
  ipra_elim h at v with [hz] using
    [coeffKernelLaw,subst_inst2,subst_coeffZero,subst_coeffScale,subst_coeffMul]

/-- One entry of the kernel statement: the reduced entry of `Y` is `g` times its cofactor. -/
private theorem kernel_entry (f κ : PTm 2) (q F R S Q' F' R' S' g x z N M Y j : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S Q' F' R' S' x)
    (ker : Γ ⊢[PRAAx] coeffKernelLaw f κ q F R S Q' F' g x z)
    (hjN : Γ ⊢[PRAAx] lt j N) (hjM : Γ ⊢[PRAAx] lt j M)
    (red : Γ ⊢[PRAAx] jetAct Q' F' R' S' M (coeffUnit Q' F' R' S') (jetMap f N x Y) ≐
      jetAct Q' F' R' S' M (coeffUnit Q' F' R' S') (jetZero Q' F' M)) :
    Γ ⊢[PRAAx] entry (jetAct q F R S N g
        (jetMap κ N z (jetAct q F R S N (coeffUnit q F R S) Y))) j ≐
      coeffScale q F one (entry (jetAct q F R S N (coeffUnit q F R S) Y) j) := by
  have eY := jet_act_at q F R S N (coeffUnit q F R S) Y j hjN
  have hz : Γ ⊢[PRAAx] inst2 f (entry (jetAct q F R S N (coeffUnit q F R S) Y) j) x ≐
      coeffZero Q' F' :=
    (congrInst2 f eY (.eqRefl x)).eqTrans
      ((coeff_map_mul f q F R S Q' F' R' S' x _ _ hom).eqTrans
        ((mul_pair_congr _ _ _ _ hom.andE₂.andE₁ (jet_map_at f N x Y j hjN).eqSymm).eqTrans
          ((jet_act_at Q' F' R' S' M _ _ j hjM).eqSymm.eqTrans
            ((entry_congr red (.eqRefl j)).eqTrans
              ((jet_act_at Q' F' R' S' M _ _ j hjM).eqTrans
                ((mul_pair_congr _ _ _ _ (.eqRefl _) (jet_zero_at Q' F' M j hjM)).eqTrans
                  (empty_product Q' F' R' S' _)))))))
  refine (jet_act_at q F R S N g _ j hjN).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_map_at κ N z _ j hjN)).eqTrans ?_
  exact (coeff_kernel_at ker _ hz).eqSymm

variable [ModularCoefficients]
variable (c b : TableContext Γ) (f : PTm 2) (x : PTm n)
  (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S b.q b.F b.R b.S x)
  (len : Γ ⊢[PRAAx] le b.N c.N)

/-- A section on vectors gives a preimage of every class of tables. -/
theorem coefficientMap_section (σ : PTm 2) (y : PTm n)
    (sec : Γ ⊢[PRAAx] coeffLeftInverse σ f b.q b.F y x) (Z : PTm n) :
    coefficientMap c b f x hom len (ofTable c (jetMap σ c.N y Z)) = ofTable b Z := by
  refine of_table_reduced_entries b _ _ ?_
  ipra_enter [hi] with [len,sec] using [subst_jetMap,subst_coeffLeftInverse]
  have hc := lt_of_lt_of_le hi len
  refine (jet_map_at f _ _ _ _ hc).eqTrans ?_
  refine (congrInst2 f (jet_map_at σ _ _ _ _ hc) (.eqRefl _)).eqTrans ?_
  exact coeff_left_inverse_at sec _

theorem coefficientMap_surjective (σ : PTm 2) (y : PTm n)
    (sec : Γ ⊢[PRAAx] coeffLeftInverse σ f b.q b.F y x) :
    Function.Surjective (coefficientMap c b f x hom len) := fun e => by
  induction e using table_ind b with
  | _ Z => exact ⟨_, coefficientMap_section c b f x hom len σ y sec Z⟩

/-- A class that maps to zero is the constant `g` times the class of the table of cofactors. -/
theorem coefficientMap_kernel (len₂ : Γ ⊢[PRAAx] le c.N b.N) (κ : PTm 2) (g z : PTm n)
    (ker : Γ ⊢[PRAAx] coeffKernelLaw f κ c.q c.F c.R c.S b.q b.F g x z) (Y : PTm n)
    (h : coefficientMap c b f x hom len (ofTable c Y) = 0) :
    ofTable c Y = constantTable c g * ofTable c (jetMap κ c.N z (reduceTable c Y)) := by
  have red : Γ ⊢[PRAAx] jetAct b.q b.F b.R b.S b.N (coeffUnit b.q b.F b.R b.S)
      (jetMap f c.N x Y) ≐
      jetAct b.q b.F b.R b.S b.N (coeffUnit b.q b.F b.R b.S) (jetZero b.q b.F b.N) :=
    (of_table_eq b).1 h
  refine (of_table_reduced c Y).symm.trans (Eq.trans ?_ (of_table_act c g _))
  refine (of_table_reduced_entries c
    (jetAct c.q c.F c.R c.S c.N g (jetMap κ c.N z (reduceTable c Y))) (reduceTable c Y) ?_).symm
  show Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift c.N) ⟶
    entry (Syn.shift (jetAct c.q c.F c.R c.S c.N g
      (jetMap κ c.N z (jetAct c.q c.F c.R c.S c.N (coeffUnit c.q c.F c.R c.S) Y)))) (var 0) ≐
    coeffScale (Syn.shift c.q) (Syn.shift c.F) one
      (entry (Syn.shift (jetAct c.q c.F c.R c.S c.N (coeffUnit c.q c.F c.R c.S) Y)) (var 0)))
  ipra_enter [hj] with [hom,ker,len₂,red] using
    [subst_jetAct,subst_jetMap,subst_coeffUnit,subst_jetZero,subst_coeffHom,subst_coeffKernelLaw]
  exact kernel_entry f κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom ker hj (lt_of_lt_of_le hj len₂) red

/-- With `f g = 0`, the kernel of the induced map is the principal ideal of the constant `g`. -/
theorem coefficientMap_ker_eq_span (len₂ : Γ ⊢[PRAAx] le c.N b.N) (κ : PTm 2) (g z : PTm n)
    (ker : Γ ⊢[PRAAx] coeffKernelLaw f κ c.q c.F c.R c.S b.q b.F g x z)
    (hg : Γ ⊢[PRAAx] inst2 f g x ≐ coeffZero b.q b.F) :
    RingHom.ker (coefficientMap c b f x hom len) = Ideal.span {constantTable c g} := by
  ext e
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  constructor
  · intro h
    induction e using table_ind c with
    | _ Y =>
      exact ⟨_, (_root_.mul_comm _ _).trans
        (coefficientMap_kernel c b f x hom len len₂ κ g z ker Y h).symm⟩
  · rintro ⟨a, rfl⟩
    rw [map_mul, coefficientMap_constant, constant_table_congr b hg, constant_table_zero]
    exact MulZeroClass.mul_zero _

/-- The target table ring is the quotient of the source table ring by the constant `g`. -/
noncomputable def coefficientQuotientEquiv (len₂ : Γ ⊢[PRAAx] le c.N b.N) (σ κ : PTm 2)
    (g y z : PTm n) (sec : Γ ⊢[PRAAx] coeffLeftInverse σ f b.q b.F y x)
    (ker : Γ ⊢[PRAAx] coeffKernelLaw f κ c.q c.F c.R c.S b.q b.F g x z)
    (hg : Γ ⊢[PRAAx] inst2 f g x ≐ coeffZero b.q b.F) :
    (Carrier c ⧸ Ideal.span {constantTable c g}) ≃+* Carrier b :=
  (Ideal.quotEquivOfEq
    (coefficientMap_ker_eq_span c b f x hom len len₂ κ g z ker hg).symm).trans
    (RingHom.quotientKerEquivOfSurjective (coefficientMap_surjective c b f x hom len σ y sec))

#print axioms coeff_kernel_at
#print axioms coefficientMap_section
#print axioms coefficientMap_surjective
#print axioms coefficientMap_kernel
#print axioms coefficientMap_ker_eq_span
#print axioms coefficientQuotientEquiv

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
