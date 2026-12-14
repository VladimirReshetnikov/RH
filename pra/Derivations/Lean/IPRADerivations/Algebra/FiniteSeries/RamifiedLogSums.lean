import IPRADerivations.Algebra.FiniteSeries.RamifiedLogWeights
import IPRADerivations.Algebra.FiniteSeries.LogWeightSums

/-! # The two finite logarithmic sums for a quadratic root

Use the same degree lattice rI for both inputs. The two primitives
shift degrees by one and two respectively. The flattened indexing
keeps both surviving pairs consecutive. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open private readLogSum from IPRADerivations.Algebra.FiniteSeries.LogWeightSums

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedInnerTerm (p h F R S N ρ U V Y χ r : PTm n) :=
  let q := pw p h
  let i := r*pred p
  jetAct q F R S N (ramifiedInner p h F R S ρ U V r (entry χ i))
    (jetPower q F R S N Y (one+i))
omit [Coefficients] in
ipra_subst ramifiedInnerTerm [pw,subst_jetAct,subst_jetPower,subst_ramifiedInner,subst_entry]

def ramifiedDifferentialTerm (p h F R S N ρ Y ω s : PTm n) :=
  let q := pw p h
  let i := s*pred p
  jetAct q F R S N (ramifiedDifferential p h F R S ρ s (entry ω i))
    (jetPower q F R S N Y i)
omit [Coefficients] in
ipra_subst ramifiedDifferentialTerm [pw,subst_jetAct,subst_jetPower,subst_ramifiedDifferential,subst_entry]

def ramifiedOuterTerm (p h F R S N ρ U V Y χ ω r s : PTm n) :=
  let q := pw p h
  let I := pred p
  jetAct q F R S N (ramifiedOuter p h F R S ρ U V r s (entry χ (r*I)) (entry ω (s*I)))
    (jetPower q F R S N Y (two+(r+s)*I))
omit [Coefficients] in
ipra_subst ramifiedOuterTerm [pw,subst_jetAct,subst_jetPower,subst_ramifiedOuter,subst_entry]

def ramifiedSumData (p h F R S N ρ U V Y a : PTm n) :=
  logSumData p h F R S N ρ Y (pairT (pairT U V) a)
omit [Coefficients] in
ipra_subst ramifiedSumData [subst_logSumData]

def ramifiedOuterData (p h F R S N d ρ U V Y χ ω : PTm n) :=
  ramifiedSumData p h F R S N ρ U V Y (pairT d (pairT χ ω))
omit [Coefficients] in
ipra_subst ramifiedOuterData [subst_ramifiedSumData]

def ramifiedInnerBody : PTm 2 :=
  readLogSum fun p h F R S N ρ Y a =>
    ramifiedInnerTerm p h F R S N ρ (fstT (fstT a)) (sndT (fstT a)) Y (sndT a)

def ramifiedDifferentialBody : PTm 2 := readLogSum ramifiedDifferentialTerm

def ramifiedOuterBody : PTm 2 :=
  readLogSum fun p h F R S N ρ Y a i =>
    let M := succ (fstT (sndT a))
    let t := sndT (sndT a)
    ramifiedOuterTerm p h F R S N ρ (fstT (fstT a)) (sndT (fstT a)) Y
      (fstT t) (sndT t) (quo i M) (rem i M)

theorem ramified_inner_at (p h F R S N ρ U V Y χ r : PTm n) :
    Γ ⊢[PRAAx] inst2 ramifiedInnerBody r (ramifiedSumData p h F R S N ρ U V Y χ) ≐
      ramifiedInnerTerm p h F R S N ρ U V Y χ r := by
  ipra_eval [ramifiedInnerBody,readLogSum,ramifiedSumData,logSumData,tripleData,subst_ramifiedInnerTerm]

theorem ramified_differential_at (p h F R S N ρ Y ω s : PTm n) :
    Γ ⊢[PRAAx] inst2 ramifiedDifferentialBody s (logSumData p h F R S N ρ Y ω) ≐
      ramifiedDifferentialTerm p h F R S N ρ Y ω s := by
  ipra_eval [ramifiedDifferentialBody,readLogSum,logSumData,tripleData,subst_ramifiedDifferentialTerm]

theorem ramified_outer_at (p h F R S N d ρ U V Y χ ω i : PTm n) :
    Γ ⊢[PRAAx] inst2 ramifiedOuterBody i (ramifiedOuterData p h F R S N d ρ U V Y χ ω) ≐
      ramifiedOuterTerm p h F R S N ρ U V Y χ ω (quo i (succ d)) (rem i (succ d)) := by
  ipra_eval [ramifiedOuterBody,readLogSum,ramifiedOuterData,ramifiedSumData,logSumData,
    tripleData,subst_ramifiedOuterTerm,quo,rem]

def ramifiedInnerSum (p h F R S N d ρ U V Y χ : PTm n) :=
  jetSum ramifiedInnerBody (pw p h) F N (succ d) (ramifiedSumData p h F R S N ρ U V Y χ)
omit [Coefficients] in
ipra_subst ramifiedInnerSum [pw,subst_jetSum,subst_ramifiedSumData]

def ramifiedDifferentialSum (p h F R S N d ρ Y ω : PTm n) :=
  jetSum ramifiedDifferentialBody (pw p h) F N (succ d) (logSumData p h F R S N ρ Y ω)
omit [Coefficients] in
ipra_subst ramifiedDifferentialSum [pw,subst_jetSum,subst_logSumData]

def ramifiedOuterSum (p h F R S N d ρ U V Y χ ω : PTm n) :=
  jetSum ramifiedOuterBody (pw p h) F N (succ d * succ d)
    (ramifiedOuterData p h F R S N d ρ U V Y χ ω)
omit [Coefficients] in
ipra_subst ramifiedOuterSum [pw,subst_jetSum,subst_ramifiedOuterData]

#print axioms ramified_inner_at
#print axioms ramified_differential_at
#print axioms ramified_outer_at

end LeanProofs.IPRA.Algebra.FiniteSeries
