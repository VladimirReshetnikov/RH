import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramStorage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramTables

/-! # A single trace order certificate for both filtered scans -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open MomentParameters (rowValues)
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalCoupled (imaginary subst_imaginary)
open RationalMatrixFamilies.PairScan (parameters subst_parameters)
open RationalMetricGraph (boundedOrder subst_boundedOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a C f X q D i : PTm n}

def orderAt (E a C f X q D i : PTm n) :=
  let h := two*f
  isRatField E a h ⋏ boundedOrder E a C h X q D ⋏ imaginary E a C h i

ipra_subst orderAt [subst_isRatField,subst_boundedOrder,subst_imaginary]

theorem stored_data (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (w M B H m z y v cfg k level N x : PTm n) (ord : Γ ⊢[PRAAx] orderAt E a C f X q D i) :
    let u := parameters M B H m z y v cfg (rowValues k f level N (storeOrder E a C x))
    let p := d.storedOrder.read w u
    let r := (d.storedOrder.output mix c K).read w u
    Γ ⊢[PRAAx] (p.atRow mix r).orderData r.f X q D i := by
  intro u p r
  have dims : Γ ⊢[PRAAx] r.f ≐ f :=
    read_count d.storedOrder mix c K w M B H m z y v cfg k f level N (storeOrder E a C x)
  have fields := stored_fields (Γ := Γ) d w M B H m z y v cfg k f level N E a C x
  change Γ ⊢[PRAAx] (p.E ≐ E) ⋏ (p.a ≐ a) ⋏ (p.C ≐ C) at fields
  ipra_rcases fields as ⟨e,u₀,t⟩
  change Γ ⊢[PRAAx] orderAt p.E p.a p.C r.f X q D i
  ipra_rw [e,u₀,t,dims] using [subst_orderAt]
  exact ord

def orders (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let p := d.read (var 0) (Syn.shift u)
    let r := (d.output mix c K).read (var 0) (Syn.shift u)
    (p.atRow mix r).orderData r.f (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i))

theorem stored_orders (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2)
    (J M B H m z y v cfg k level N x : PTm n) (ord : Γ ⊢[PRAAx] orderAt E a C f X q D i) :
    let u := parameters M B H m z y v cfg (rowValues k f level N (storeOrder E a C x))
    Γ ⊢[PRAAx] d.storedOrder.orders mix c K J u X q D i := by
  dsimp only [orders]
  ipra_enter [hw] with [ord] using [subst_orderAt,rowValues,subst_storeOrder]
  exact stored_data d mix c K _ _ _ _ _ _ _ _ _ _ _ _ _ ord

#print axioms stored_data
#print axioms stored_orders

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
