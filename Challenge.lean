module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.RootSystem.Base

@[expose] public section
set_option maxSynthPendingDepth 3

namespace Mathoverflow390465
open Equiv (Perm ofBijective)
open Fin (last castAdd natAdd mk_lt_mk)
open Module (finrank finBasis Basis)
open Function (Injective Bijective)
open DirectSum (toModule toModule_lof lof lof_eq_of of_mul_of component)
open RingQuot (mkAlgHom mkAlgHom_rel liftAlgHom liftAlgHom_mkAlgHom_apply)
open Submodule (liftQ)
open Submodule.Quotient (mk_eq_zero)
open List (finRange)
open Finset (sum_congr sum_add_distrib)
open Nat (lt_succ_self)
open Or (inl inr)
open Ideal.Quotient (eq_zero_iff_mem mkₐ liftₐ algHom_ext)
open Algebra (adjoin subset_adjoin)
open Fin (val_castSucc)
open Units (val_one)
open scoped DirectSum

universe u v
abbrev Cochain (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] (p : ℕ) :
    Type (max u v) := L [⋀^Fin p]→ₗ[K] K
def ceArg {L : Type v} [Bracket L L] {p : ℕ} (r s : Fin (p + 1)) (x : Fin (p + 2) → L) :
    Fin (p + 1) → L :=
  Fin.cases ⁅x r.castSucc, x s.succ⁆ fun t => x (r.castSucc.succAbove (s.succAbove t))
lemma fj {K : Type u} [Field K] {M : Type v} [AddCommGroup M] [Module K M] {m : ℕ}
    (F : MultilinearMap K (fun _ : Fin m => M) K)
    (q : ∀ (x : Fin m → M) (k : ℕ) (s : k + 1 < m),
      x ⟨k, Nat.lt_of_succ_lt s⟩ = x ⟨k + 1, s⟩ → F x = 0)
    (x : Fin m → M) (i j : Fin m) (hx : x i = x j) (r : i ≠ j) : F x = 0 := by sorry
section CeWedge
open Finset Function Equiv
variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
variable (K) in
def ceRaw {p : ℕ} (f : Cochain K L (p + 1)) (x : Fin (p + 2) → L) : K :=
  ∑ r : Fin (p + 1), ∑ s ∈ Ici r, (-1 : K) ^ (r.1 + s.1 + 1) * f (ceArg r s x)
lemma gd {p : ℕ} (f : Cochain K L (p + 1)) (x : Fin (p + 2) → L) (i : Fin (p + 2)) :
    (∀ y z, ceRaw K f (update x i (y + z)) = ceRaw K f (update x i y) + ceRaw K f (update x i z)) ∧
    ∀ (c : K) y, ceRaw K f (update x i (c • y)) = c • ceRaw K f (update x i y) := by sorry
lemma gU {p : ℕ} (f : Cochain K L (p + 1)) (x : Fin (p + 2) → L) (m : ℕ)
    (hm : m + 1 < p + 2) (hx : x ⟨m, Nat.lt_of_succ_lt hm⟩ = x ⟨m + 1, hm⟩) :
    ceRaw K f x = 0 := by sorry
def ceMultilinear {p : ℕ} (f : Cochain K L (p + 1)) :
    MultilinearMap K (fun _ : Fin (p + 2) => L) K where
  toFun := ceRaw K f
  map_update_add' {inst} x i := Subsingleton.elim inst _ ▸ (gd f x i).1
  map_update_smul' {inst} x i := Subsingleton.elim inst _ ▸ (gd f x i).2
def differential (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] :
    (p : ℕ) → Cochain K L p →ₗ[K] Cochain K L (p + 1)
  | 0 => 0
  | _ + 1 =>
    { toFun f := ⟨ceMultilinear f, fj (ceMultilinear f) (gU f)⟩
      map_add' f g := AlternatingMap.ext fun x => (sum_congr (rfl : univ = _) fun r _ =>
        (sum_congr (rfl : Ici r = _) fun s _ => mul_add _ (f (ceArg r s x)) (g _)).trans
          sum_add_distrib).trans sum_add_distrib
      map_smul' c f := AlternatingMap.ext fun x => (sum_congr (rfl : univ = _) fun r _ =>
        (sum_congr (rfl : Ici r = _) fun s _ => mul_left_comm _ c (f (ceArg r s x))).trans
          (mul_sum (Ici r) _ c).symm).trans (mul_sum univ _ c).symm }
def IsShuffle (p q : ℕ) (σ : Perm (Fin (p + q))) : Prop :=
  StrictMono (fun i : Fin p => σ (castAdd q i)) ∧ StrictMono (fun j : Fin q => σ (natAdd p j))
instance instDecidablePredIsShuffle (p q : ℕ) : DecidablePred (IsShuffle p q) := fun σ =>
  decidable_of_iff ((∀ a b : Fin p, a < b → (σ (castAdd q a)).1 < (σ (castAdd q b)).1) ∧
    ∀ a b : Fin q, a < b → (σ (natAdd p a)).1 < (σ (natAdd p b)).1)
    ⟨fun ⟨u, v⟩ => ⟨fun _ _ h => u _ _ h, fun _ _ h => v _ _ h⟩,
     fun ⟨u, v⟩ => ⟨fun _ _ h => u h, fun _ _ h => v h⟩⟩
def wedgeRaw {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) (x : Fin (p + q) → L) : K :=
  ∑ σ ∈ univ.filter (IsShuffle p q), ((Perm.sign σ : ℤ) : K) *
    (f (fun i => x (σ (castAdd q i))) * g (fun j => x (σ (natAdd p j))))
lemma gq {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) (x : Fin (p + q) → L) (k : ℕ)
    (w : k + 1 < p + q) (hx : x ⟨k, Nat.lt_of_succ_lt w⟩ = x ⟨k + 1, w⟩) :
    wedgeRaw f g x = 0 := by sorry
lemma eT {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) (x : Fin (p + q) → L) (i : Fin (p + q)) :
    (∀ y z, wedgeRaw f g (update x i (y + z)) =
      wedgeRaw f g (update x i y) + wedgeRaw f g (update x i z)) ∧
    ∀ (c : K) y, wedgeRaw f g (update x i (c • y)) = c • wedgeRaw f g (update x i y) := by sorry
def wedgeMultilinear {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) :
    MultilinearMap K (fun _ : Fin (p + q) => L) K where
  toFun := wedgeRaw f g
  map_update_add' {inst} x i := Subsingleton.elim inst _ ▸ (eT f g x i).1
  map_update_smul' {inst} x i := Subsingleton.elim inst _ ▸ (eT f g x i).2
def wedgeApp {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) : Cochain K L (p + q) :=
  ⟨wedgeMultilinear f g, fj (wedgeMultilinear f g) (gq f g)⟩
def cochainWedge (p q : ℕ) : Cochain K L p →ₗ[K] Cochain K L q →ₗ[K] Cochain K L (p + q) where
  toFun f := ⟨⟨wedgeApp f, fun _ _ => AlternatingMap.ext fun _ =>
      (sum_congr rfl fun _ _ => (congrArg _ (mul_add ..)).trans (mul_add ..)).trans
        sum_add_distrib⟩,
    fun _ _ => AlternatingMap.ext fun _ =>
      (sum_congr rfl fun _ _ => (congrArg _ (mul_left_comm ..)).trans (mul_left_comm ..)).trans
        (mul_sum ..).symm⟩
  map_add' _ _ := LinearMap.ext fun _ => AlternatingMap.ext fun _ =>
    (sum_congr rfl fun _ _ => (congrArg _ (add_mul ..)).trans (mul_add ..)).trans sum_add_distrib
  map_smul' _ _ := LinearMap.ext fun _ => AlternatingMap.ext fun _ =>
    (sum_congr rfl fun _ _ => (congrArg _ (mul_assoc ..)).trans (mul_left_comm ..)).trans
      (mul_sum ..).symm
variable (K L) in
def cochainOne : Cochain K L 0 := AlternatingMap.constOfIsEmpty K L (Fin 0) (1 : K)
end CeWedge
section ShuffleSign
open Finset
variable {ι : Type*} [LinearOrder ι]
def shuffleInv (A B : Finset ι) : ℕ := #{ab ∈ A ×ˢ B | ab.2 < ab.1}
def shuffleSign (A B : Finset ι) : ℤ := (-1 : ℤ) ^ shuffleInv A B
end ShuffleSign
abbrev SetPartitionSpace (K : Type u) (W : Type*) := W → K
def spBasis (K : Type u) [Field K] {W : Type*} [DecidableEq W] (w : W) :
    SetPartitionSpace K W := fun w' => if w' = w then 1 else 0
section SpMul
open Finset
variable {K : Type u} [Field K] {W ι : Type*} [Fintype W] [LinearOrder ι]
variable (K) in
noncomputable def spMulRaw (Φ : W → Finset ι) (a b : SetPartitionSpace K W) (w : W) : K :=
  ∑ u, ∑ v, if Disjoint (Φ u) (Φ v) ∧ Φ u ∪ Φ v = Φ w then
    a u * b v * (shuffleSign (Φ u) (Φ v) : K) else 0
lemma e8 (Φ : W → Finset ι) :
    (∀ a b c, spMulRaw K Φ a (b + c) = spMulRaw K Φ a b + spMulRaw K Φ a c) ∧
    (∀ a (r : K) b, spMulRaw K Φ a (r • b) = r • spMulRaw K Φ a b) ∧
    (∀ a b c, spMulRaw K Φ (a + b) c = spMulRaw K Φ a c + spMulRaw K Φ b c) ∧
    ∀ (r : K) a b, spMulRaw K Φ (r • a) b = r • spMulRaw K Φ a b := by sorry
variable (K) in
noncomputable def spMul (Φ : W → Finset ι) :
    SetPartitionSpace K W →ₗ[K] SetPartitionSpace K W →ₗ[K] SetPartitionSpace K W where
  toFun a := ⟨⟨spMulRaw K Φ a, (e8 Φ).1 a⟩, (e8 Φ).2.1 a⟩
  map_add' a b := LinearMap.ext ((e8 Φ).2.2.1 a b)
  map_smul' r a := LinearMap.ext ((e8 Φ).2.2.2 r a)
lemma d4 {Φ : W → Finset ι} (hΦ : Injective Φ)
    (g : ∀ u v z, Disjoint (Φ u) (Φ v) → Disjoint (Φ v) (Φ z) → Disjoint (Φ u) (Φ z) →
      ∀ w, Φ u ∪ Φ v ∪ Φ z = Φ w → ((∃ uv, Φ u ∪ Φ v = Φ uv) ↔ (∃ vz, Φ v ∪ Φ z = Φ vz)))
    (a b c : SetPartitionSpace K W) :
    spMul K Φ (spMul K Φ a b) c = spMul K Φ a (spMul K Φ b c) := by sorry
end SpMul
section WedgeThms
variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
variable (K L) in
theorem differential_comp_differential (p : ℕ) :
    (differential K L (p + 1)).comp (differential K L p) = 0 := by sorry
theorem differential_cochainWedge {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) :
    differential K L (p + q) (cochainWedge _ _ f g) =
      (cochainWedge _ _ (differential K L p f) g).domDomCongr
        (finCongr (Nat.add_right_comm p 1 q)) + ((-1 : K) ^ p) •
        (cochainWedge _ _ f (differential K L q g)).domDomCongr
          (finCongr (Nat.add_assoc p q 1).symm) := by sorry
theorem cochainWedge_assoc {p q r : ℕ} (f : Cochain K L p) (g : Cochain K L q)
    (h : Cochain K L r) :
    (cochainWedge _ _ (cochainWedge _ _ f g) h).domDomCongr (finCongr (Nat.add_assoc p q r)) =
      cochainWedge _ _ f (cochainWedge _ _ g h) := by sorry
theorem cochainWedge_comm {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) :
    cochainWedge _ _ g f =
      ((-1 : K) ^ (p * q)) • (cochainWedge _ _ f g).domDomCongr (finCongr (Nat.add_comm p q))
    := by sorry
end WedgeThms
section Cup
variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
def Cocycle (p : ℕ) : Submodule K (Cochain K L p) := LinearMap.ker (differential K L p)
def Coboundary : (p : ℕ) → Submodule K (Cochain K L p)
  | 0 => ⊥
  | p + 1 => LinearMap.range (differential K L p)
abbrev LieCohomology (p : ℕ) : Type (max u v) := ↥((Cocycle K L p).map (Coboundary K L p).mkQ)
noncomputable instance instAddCommGroupLieCohomology (p : ℕ) :
    AddCommGroup (LieCohomology K L p) := ((Cocycle K L p).map (Coboundary K L p).mkQ).addCommGroup
noncomputable instance instModuleLieCohomology (p : ℕ) : Module K (LieCohomology K L p) :=
  ((Cocycle K L p).map (Coboundary K L p).mkQ).module
variable {K L}
def cohomologyMk {p : ℕ} (f : Cocycle K L p) : LieCohomology K L p :=
  ⟨Submodule.Quotient.mk f.1, ⟨f.1, f.2, rfl⟩⟩
variable [FiniteDimensional K L]
lemma eV (p q : ℕ) (f : Cocycle K L p) :
    Coboundary K L q ≤ LinearMap.ker ((Coboundary K L (p + q)).mkQ ∘ₗ cochainWedge p q f.1)
    := by sorry
lemma gr (p q : ℕ) (f : Cocycle K L p) (y : LieCohomology K L q) :
    (liftQ (Coboundary K L q) ((Coboundary K L (p + q)).mkQ ∘ₗ cochainWedge p q f.1)
      (eV p q f) ∘ₗ ((Cocycle K L q).map (Coboundary K L q).mkQ).subtype) y ∈
      (Cocycle K L (p + q)).map (Coboundary K L (p + q)).mkQ := by sorry
noncomputable def cohomologyCupRightFun (p q : ℕ) (f : Cocycle K L p) :
    LieCohomology K L q →ₗ[K] LieCohomology K L (p + q) :=
  LinearMap.codRestrict ((Cocycle K L (p + q)).map (Coboundary K L (p + q)).mkQ)
    (liftQ (Coboundary K L q) ((Coboundary K L (p + q)).mkQ ∘ₗ cochainWedge p q f.1)
      (eV p q f) ∘ₗ ((Cocycle K L q).map (Coboundary K L q).mkQ).subtype)
    (gr p q f)
lemma eX (p q : ℕ) : (∀ f₁ f₂, cohomologyCupRightFun p q (f₁ + f₂) =
      cohomologyCupRightFun (K := K) (L := L) p q f₁ + cohomologyCupRightFun p q f₂) ∧
    ∀ (c : K) (f : Cocycle K L p), cohomologyCupRightFun p q (c • f) =
      c • cohomologyCupRightFun p q f := by sorry
noncomputable def cohomologyCupRight (p q : ℕ) :
    Cocycle K L p →ₗ[K] LieCohomology K L q →ₗ[K] LieCohomology K L (p + q) :=
  ⟨⟨cohomologyCupRightFun p q, (eX p q).1⟩, (eX p q).2⟩
lemma f9 (p q : ℕ) (f₁ f₂ : Cocycle K L p)
    (h : (Coboundary K L p).mkQ f₁.1 = (Coboundary K L p).mkQ f₂.1) :
    cohomologyCupRight p q f₁ = cohomologyCupRight p q f₂ := by sorry
noncomputable def cohomologyCup (p q : ℕ) :
    LieCohomology K L p →ₗ[K] LieCohomology K L q →ₗ[K] LieCohomology K L (p + q) :=
  let r := cohomologyCupRight (K := K) (L := L) p q; let m := (Coboundary K L p).mkQ
  let w (x : LieCohomology K L p) : Cocycle K L p := ⟨x.2.choose, x.2.choose_spec.1⟩
  ⟨⟨fun x => r (w x), fun x y => (f9 p q (w (x + y)) (w x + w y) ((x + y).2.choose_spec.2.trans
    ((congrArg₂ (· + ·) x.2.choose_spec.2.symm y.2.choose_spec.2.symm).trans
      (map_add m (w x).1 (w y).1).symm))).trans (map_add r (w x) (w y))⟩,
   fun c x => (f9 p q (w (c • x)) (c • w x) ((c • x).2.choose_spec.2.trans
    ((congrArg (c • ·) x.2.choose_spec.2.symm).trans (map_smul m c (w x).1).symm))).trans
      (map_smul r c (w x))⟩
end Cup
section GradedAlg
variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
abbrev CohomologyAlgebra : Type (max u v) := ⨁ p : ℕ, LieCohomology K L p
def cohomologyOne : LieCohomology K L 0 := cohomologyMk ⟨cochainOne K L, rfl⟩
def cohomologyAlgebraMap : K →+ LieCohomology K L 0 :=
  ⟨⟨(· • cohomologyOne K L), zero_smul K _⟩, fun a b => add_smul a b _⟩
noncomputable instance instGNonUnitalNonAssocSemiringLieCohomology [FiniteDimensional K L] :
    DirectSum.GNonUnitalNonAssocSemiring (fun p : ℕ => LieCohomology K L p) where
  mul a b := cohomologyCup _ _ a b
  mul_zero _ := map_zero _
  zero_mul := LinearMap.map_zero₂ (cohomologyCup _ _)
  mul_add _ := map_add _
  add_mul := LinearMap.map_add₂ (cohomologyCup _ _)
instance instGOneLieCohomology : GradedMonoid.GOne (fun p : ℕ => LieCohomology K L p) :=
  ⟨cohomologyOne K L⟩
noncomputable def cohomologyOf (p : ℕ) : LieCohomology K L p →ₗ[K] CohomologyAlgebra K L :=
  lof K ℕ (fun q => LieCohomology K L q) p
variable {K L} [FiniteDimensional K L]
lemma dh (c : K) (p : ℕ) (x : LieCohomology K L p) :
    GradedMonoid.mk (0 + p) (cohomologyCup 0 p (c • cohomologyOne K L) x) =
      GradedMonoid.mk p (c • x) := by sorry
lemma ez (c : K) (p : ℕ) (x : LieCohomology K L p) :
    GradedMonoid.mk (p + 0) (cohomologyCup p 0 x (c • cohomologyOne K L)) =
      GradedMonoid.mk p (c • x) := by sorry
lemma gV (a b c : GradedMonoid fun p : ℕ => LieCohomology K L p) :
    GradedMonoid.mk (a.1 + b.1 + c.1)
      (cohomologyCup (a.1 + b.1) c.1 (cohomologyCup a.1 b.1 a.2 b.2) c.2) =
    GradedMonoid.mk (a.1 + (b.1 + c.1))
      (cohomologyCup a.1 (b.1 + c.1) a.2 (cohomologyCup b.1 c.1 b.2 c.2)) := by sorry
theorem cohomologyAlgebra_gradedComm {p q : ℕ} (x : LieCohomology K L p)
    (y : LieCohomology K L q) : cohomologyOf K L q y * cohomologyOf K L p x =
      ((-1 : K) ^ (p * q)) • (cohomologyOf K L p x * cohomologyOf K L q y) := by sorry
variable (K L)
noncomputable instance instGRingLieCohomology :
    DirectSum.GRing (fun p : ℕ => LieCohomology K L p) where
  one := cohomologyOne K L
  one_mul := fun ⟨p, x⟩ => one_smul K (cohomologyOne K L) ▸
    (dh 1 p x).trans (congrArg _ (one_smul K x))
  mul_one := fun ⟨p, x⟩ => one_smul K (cohomologyOne K L) ▸
    (ez 1 p x).trans (congrArg _ (one_smul K x))
  mul_assoc := gV
  natCast n := (n : K) • cohomologyOne K L
  natCast_zero := (congrArg (· • _) Nat.cast_zero).trans (zero_smul K _)
  natCast_succ n := (congrArg (· • _) (Nat.cast_succ n)).trans
    ((add_smul (n : K) 1 _).trans (congrArg _ (one_smul K _)))
  intCast n := (n : K) • cohomologyOne K L
  intCast_ofNat n := congrArg (· • _) (Int.cast_natCast n)
  intCast_negSucc_ofNat n := (congrArg (· • _) (Int.cast_negSucc n)).trans (neg_smul _ _)
noncomputable instance instGAlgebraLieCohomology :
    DirectSum.GAlgebra K (fun p : ℕ => LieCohomology K L p) where
  toFun := cohomologyAlgebraMap K L
  map_one := one_smul K _
  map_mul a b := (congrArg (GradedMonoid.mk 0) (mul_smul a b _)).trans
    (dh a 0 (b • cohomologyOne K L)).symm
  commutes c := fun ⟨p, x⟩ => (dh c p x).trans (ez c p x).symm
  smul_def c := fun ⟨p, x⟩ => (dh c p x).symm
noncomputable def cohomologyDeg (p : ℕ) : Submodule K (CohomologyAlgebra K L) where
  carrier := Set.range (cohomologyOf K L p)
  add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, (map_add _ x y).trans (congrArg₂ _ hx hy)⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := fun c _ ⟨x, hx⟩ => ⟨c • x, (map_smul _ c x).trans (congrArg (c • ·) hx)⟩
end GradedAlg
structure GradedAlgEquiv (K : Type*) [CommSemiring K]
    {A : Type*} [Ring A] [Algebra K A] (Adeg : ℕ → Submodule K A)
    {B : Type*} [Ring B] [Algebra K B] (Bdeg : ℕ → Submodule K B) extends A ≃ₐ[K] B where
  map_mem_deg : ∀ (p : ℕ) (a : A), a ∈ Adeg p ↔ toAlgEquiv a ∈ Bdeg p
section RootAndKostant
open Finset RootPairing
section RootBasic
variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
def PosRoot (P : RootPairing ι R M N) (b : P.Base) : Type _ := {i : ι // b.IsPos i}
def mkPosRoot (P : RootPairing ι R M N) (b : P.Base) (i : ι) (hi : b.IsPos i) : PosRoot P b :=
  ⟨i, hi⟩
def IsPosRootSum (P : RootPairing ι R M N) (b : P.Base) (α β γ : PosRoot P b) : Prop :=
  P.root γ.1 = P.root α.1 + P.root β.1
def IsAddBiconvex (P : RootPairing ι R M N) (b : P.Base) (S : Finset (PosRoot P b)) : Prop :=
  (∀ α β γ, IsPosRootSum P b α β γ → α ∈ S → β ∈ S → γ ∈ S) ∧
    (∀ α β γ, IsPosRootSum P b α β γ → γ ∈ S → α ∈ S ∨ β ∈ S)
omit [CharZero R] in
lemma bh (P : RootPairing ι R M N) [P.IsRootSystem] :
    Injective P.weylGroupToPerm := by sorry
end RootBasic
section RootFin
variable {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
noncomputable instance instFintypePosRoot (P : RootPairing ι R M N) (b : P.Base) :
    Fintype (PosRoot P b) :=
  @Subtype.fintype ι b.IsPos (fun _ => Classical.propDecidable _) inferInstance
noncomputable def weylInvSet (P : RootPairing ι R M N) (b : P.Base) (w : P.weylGroup) :
    Finset (PosRoot P b) :=
  @Finset.filter (PosRoot P b) (fun α => ¬ b.IsPos (P.weylGroupToPerm w⁻¹ α.1))
    (fun _ => Classical.propDecidable _) univ
omit [CharZero R] in
noncomputable instance instFintypeWeylGroup (P : RootPairing ι R M N) [P.IsRootSystem] :
    Fintype P.weylGroup :=
  let _ := Classical.typeDecidableEq ι
  Fintype.ofInjective P.weylGroupToPerm (bh P)
lemma aC {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base) :
    Injective (weylInvSet P b) := by sorry
theorem isAddBiconvex_iff_existsUnique_weylInvSet {ι R M N : Type*} [Fintype ι] [CommRing R]
    [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (S : Finset (PosRoot P b)) :
    IsAddBiconvex P b S ↔ ∃! w : P.weylGroup, weylInvSet P b w = S := by sorry
lemma dS [IsDomain R] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) [DecidableEq (PosRoot P b)]
    (u v z : P.weylGroup) (t : Disjoint (weylInvSet P b u) (weylInvSet P b v))
    (d2 : Disjoint (weylInvSet P b v) (weylInvSet P b z))
    (s : Disjoint (weylInvSet P b u) (weylInvSet P b z)) (w : P.weylGroup)
    (hw : weylInvSet P b u ∪ weylInvSet P b v ∪ weylInvSet P b z = weylInvSet P b w) :
    (∃ uv, weylInvSet P b u ∪ weylInvSet P b v = weylInvSet P b uv) ↔
      (∃ vz, weylInvSet P b v ∪ weylInvSet P b z = weylInvSet P b vz) := by sorry
end RootFin
def InversionAlgebra (K : Type u) [Field K] {ι R M N : Type*} [Fintype ι] [CommRing R]
    [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [P.IsRootSystem] (b : P.Base) [LinearOrder (PosRoot P b)] :
    Type _ := P.weylGroup → K
section InversionAlgebraInstances
variable {K : Type u} [Field K] {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
  [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} [ord : LinearOrder (PosRoot P b)]
instance instAddCommGroupInversionAlgebra : AddCommGroup (InversionAlgebra K P b) := Pi.addCommGroup
instance instModuleInversionAlgebra : Module K (InversionAlgebra K P b) :=
  Pi.module P.weylGroup (fun _ => K) K
noncomputable def invBasis (K : Type u) [Field K] (P : RootPairing ι R M N) [P.IsRootSystem]
    (b : P.Base) [LinearOrder (PosRoot P b)] (w : P.weylGroup) : InversionAlgebra K P b :=
  @spBasis K _ P.weylGroup (Classical.typeDecidableEq _) w
lemma fq (a : InversionAlgebra K P b) : spMul K (weylInvSet P b) (invBasis K P b 1) a = a
    := by sorry
lemma fa (a : InversionAlgebra K P b) : spMul K (weylInvSet P b) a (invBasis K P b 1) = a
    := by sorry
noncomputable instance instRingInversionAlgebra : Ring (InversionAlgebra K P b) :=
  { (inferInstance : AddCommGroup (InversionAlgebra K P b)) with
    mul x y := spMul K (weylInvSet P b) x y, one := invBasis K P b 1
    one_mul := fq, mul_one := fa
    mul_assoc := d4 (aC P b) (dS P b)
    zero_mul x := LinearMap.congr_fun (map_zero (spMul K (weylInvSet P b))) x
    mul_zero x := map_zero (spMul K (weylInvSet P b) x)
    left_distrib x y z := map_add (spMul K (weylInvSet P b) x) y z
    right_distrib x y z := LinearMap.congr_fun (map_add (spMul K (weylInvSet P b)) x y) z }
noncomputable instance instAlgebraInversionAlgebra : Algebra K (InversionAlgebra K P b) :=
  Algebra.ofModule (fun r x y => LinearMap.congr_fun (map_smul (spMul K (weylInvSet P b)) r x) y)
    fun r x y => map_smul (spMul K (weylInvSet P b) x) r y
noncomputable def inversionDeg (K : Type u) [Field K] (P : RootPairing ι R M N) [P.IsRootSystem]
    (b : P.Base) [LinearOrder (PosRoot P b)] (p : ℕ) : Submodule K (InversionAlgebra K P b) where
  carrier := {a | ∀ w : P.weylGroup, (weylInvSet P b w).card ≠ p → a w = 0}
  add_mem' ha hb w hw := (congrArg₂ (· + ·) (ha w hw) (hb w hw)).trans (add_zero 0)
  zero_mem' _ _ := rfl
  smul_mem' c _ ha w hw := (congrArg (c * ·) (ha w hw)).trans (mul_zero c)
theorem invBasis_mul_eq (u v w : P.weylGroup) (hd : Disjoint (weylInvSet P b u) (weylInvSet P b v))
    (hun : weylInvSet P b u ∪ weylInvSet P b v = weylInvSet P b w) :
    invBasis K P b u * invBasis K P b v =
      (shuffleSign (weylInvSet P b u) (weylInvSet P b v) : K) • invBasis K P b w := by sorry
theorem invBasis_mul_eq_zero (u v : P.weylGroup)
    (h : ¬ (Disjoint (weylInvSet P b u) (weylInvSet P b v) ∧
      ∃ w : P.weylGroup, weylInvSet P b u ∪ weylInvSet P b v = weylInvSet P b w)) :
    invBasis K P b u * invBasis K P b v = 0 := by sorry
noncomputable def invBasisFamily (K : Type u) [Field K] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) [LinearOrder (PosRoot P b)] :
    Basis P.weylGroup K (InversionAlgebra K P b) :=
  Basis.ofEquivFun (LinearEquiv.refl K (P.weylGroup → K))
end InversionAlgebraInstances
section SemisimpleKostant
open LieAlgebra LieModule IsKilling RootPairing
variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
noncomputable def maxNilpotentSubmodule (b : (rootSystem H).Base) : Submodule K L :=
  ⨆ α : PosRoot (rootSystem H) b, (rootSpace H α.1.1).toSubmodule
lemma dY (b : (rootSystem H).Base) {x y : L} (hx : x ∈ maxNilpotentSubmodule H b)
    (hy : y ∈ maxNilpotentSubmodule H b) : ⁅x, y⁆ ∈ maxNilpotentSubmodule H b := by sorry
noncomputable def maxNilpotent (b : (rootSystem H).Base) : LieSubalgebra K L :=
  { maxNilpotentSubmodule H b with lie_mem' := dY H b }
theorem maxNilpotent_isNilpotent (b : (rootSystem H).Base) :
    LieRing.IsNilpotent (maxNilpotent H b) := by sorry
end SemisimpleKostant
section SemisimpleKostant2
open LieAlgebra LieModule IsKilling RootPairing
variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
theorem semisimple_cohomology_iso_inversionAlgebra (b : (rootSystem H).Base)
    [LinearOrder (PosRoot (rootSystem H) b)] :
    Nonempty (GradedAlgEquiv K (inversionDeg K (rootSystem H) b)
      (cohomologyDeg K (maxNilpotent H b))) := by sorry
theorem splitSemisimple_cohomology_structure {L' : Type v} [LieRing L'] [LieAlgebra K L']
    [FiniteDimensional K L'] [LieAlgebra.IsSemisimple K L'] (H' : LieSubalgebra K L')
    [H'.IsCartanSubalgebra] [LieModule.IsTriangularizable K H' L'] (b : (rootSystem H').Base)
    [LinearOrder (PosRoot (rootSystem H') b)] :
    Nonempty (GradedAlgEquiv K (inversionDeg K (rootSystem H') b)
      (cohomologyDeg K (maxNilpotent H' b))) ∧
    finrank K (CohomologyAlgebra K (maxNilpotent H' b)) = Fintype.card (rootSystem H').weylGroup ∧
    ∀ p : ℕ, finrank K (LieCohomology K (maxNilpotent H' b) p) =
      (@Finset.filter (rootSystem H').weylGroup
        (fun w => (weylInvSet (rootSystem H') b w).card = p)
        (fun _ => Classical.propDecidable _) univ).card := by sorry
end SemisimpleKostant2
end RootAndKostant
section SectionP3
open Finset LieRing LieAlgebra
section SemisimpleCorollaries
open RootPairing
section FlipAux
variable {ι' S A B : Type*} [Finite ι'] [CommRing S] [CharZero S] [IsDomain S] [AddCommGroup A]
  [Module S A] [Module.IsTorsionFree S A] [AddCommGroup B] [Module S B] [Module.IsTorsionFree S B]
  (Q : RootPairing ι' S A B) [Q.IsCrystallographic] [Q.IsReduced] (c : Q.Base)
lemma cF (i : ι') : c.flip.IsPos i ↔ c.IsPos i := by sorry
end FlipAux
variable {K : Type u} [Field K] {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M]
section Flip
variable [Module.IsTorsionFree R M] [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N] (P :
  RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
def posRootFlipEquiv : PosRoot P b ≃ PosRoot P.flip b.flip := ⟨fun α => ⟨α.1, (cF P
  b α.1).2 α.2⟩, fun α => ⟨α.1, (cF P b α.1).1 α.2⟩, fun _ => rfl, fun _ => rfl⟩
open scoped Classical in
theorem inversionAlgebra_flip_iso [LinearOrder (PosRoot P b)] [LinearOrder (PosRoot P.flip b.flip)]
  (hord : ∀ α β : PosRoot P b, posRootFlipEquiv P b α < posRootFlipEquiv P b β ↔ α < β) : Nonempty
  (GradedAlgEquiv K (inversionDeg K P b) (inversionDeg K P.flip b.flip)) := by sorry
end Flip
variable [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [P.IsRootSystem]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
noncomputable def longestWeyl : P.weylGroup := ((isAddBiconvex_iff_existsUnique_weylInvSet P b
  univ).mp ⟨fun _ _ _ _ _ _ => mem_univ _, fun _ _ _ _ _ => .inl (mem_univ _)⟩).choose
theorem weylInvSet_longestWeyl : weylInvSet P b (longestWeyl P b) = Finset.univ := by sorry
theorem weylInvSet_mul_longestWeyl [DecidableEq (PosRoot P b)] (w : P.weylGroup) : weylInvSet P b (w
  * longestWeyl P b) = Finset.univ \ weylInvSet P b w := by sorry
theorem inversionAlgebra_poincareDuality [LinearOrder (PosRoot P b)] : (∀ u v : P.weylGroup,
  (invBasis K P b u * invBasis K P b v) (longestWeyl P b) ≠ 0 ↔ v = u * longestWeyl P b) ∧ (∀ u :
  P.weylGroup, invBasis K P b u * invBasis K P b (u * longestWeyl P b) = (shuffleSign (weylInvSet P
  b u) (Finset.univ \ weylInvSet P b u) : K) • invBasis K P b (longestWeyl P b)) ∧ (∀ (p : ℕ) (x :
  InversionAlgebra K P b), x ∈ inversionDeg K P b p → x ≠ 0 → ∃ y ∈ inversionDeg K P b (Fintype.card
  (PosRoot P b) - p), (x * y) (longestWeyl P b) ≠ 0) := by sorry
noncomputable def inversionAugIdeal [LinearOrder (PosRoot P b)] :
    Submodule K (InversionAlgebra K P b) where
  carrier := {a | a 1 = 0}
  add_mem' hx hy := add_zero (0 : K) ▸ congrArg₂ (· + ·) hx hy
  zero_mem' := rfl
  smul_mem' c {_} hx := mul_zero c ▸ congrArg (c * ·) hx
open scoped Classical in
theorem inversionAlgebra_flag_vanishing [LinearOrder (PosRoot P b)] : (∀ w : P.weylGroup, w ≠ 1 →
  invBasis K P b w * invBasis K P b w = 0) ∧ (∀ (m : ℕ) (w : Fin m → P.weylGroup), (List.ofFn (fun i
  => invBasis K P b (w i))).prod ≠ 0 ↔ ∀ i j : Fin m, i < j → invBasis K P b (w i) * invBasis K P b
  (w j) ≠ 0) := by sorry
theorem inversionAlgebra_cupLength_eq_rank [LinearOrder (PosRoot P b)] : (∀ f : Fin (b.support.card
  + 1) → InversionAlgebra K P b, (∀ i, f i ∈ inversionAugIdeal P b) → (List.ofFn f).prod = 0) ∧ (∃ w
  : Fin b.support.card → P.weylGroup, (∀ i, w i ≠ 1) ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (List.ofFn (fun i
  => invBasis K P b (w i))).prod = (ε : K) • invBasis K P b (longestWeyl P b)) := by sorry
def IsIndecompWeyl [DecidableEq (PosRoot P b)] (w : P.weylGroup) : Prop := w ≠ 1 ∧ ¬ ∃ u v :
  P.weylGroup, u ≠ 1 ∧ v ≠ 1 ∧ Disjoint (weylInvSet P b u) (weylInvSet P b v) ∧ weylInvSet P b u ∪
  weylInvSet P b v = weylInvSet P b w
theorem inversionAlgebra_minimalGenerators [LinearOrder (PosRoot P b)] :
    let indecompSet : Finset P.weylGroup := @Finset.filter P.weylGroup (IsIndecompWeyl P b) (fun _
      => Classical.propDecidable _) Finset.univ
    adjoin K ((invBasis K P b) '' (indecompSet : Set P.weylGroup)) = ⊤ ∧
    ∀ G : Finset (InversionAlgebra K P b), (↑G : Set (InversionAlgebra K P b)) ⊆ (inversionAugIdeal
      (K := K) P b : Set _) → adjoin K (↑G : Set (InversionAlgebra K P b)) = ⊤ →
      indecompSet.card ≤ G.card := by sorry
def IsDynkinIndependent (J : Finset ι) : Prop := (J : Set ι) ⊆ (b.support : Set ι) ∧ ∀ i ∈ J, ∀ j ∈
  J, i ≠ j → P.pairingIn ℤ i j = 0
theorem inversionAlgebra_degOne_subalgebra_finrank [LinearOrder (PosRoot P b)] : finrank K
  (adjoin K (inversionDeg K P b 1 : Set (InversionAlgebra K P b))) = (@Finset.filter (Finset
  ι) (IsDynkinIndependent P b) (fun _ => Classical.propDecidable _) b.support.powerset).card
    := by sorry
end SemisimpleCorollaries
section SkewAux
open Matrix
variable {K : Type u} [Field K] {m : ℕ}
lemma dK (F : Matrix (Fin m) (Fin m) K) :
    let P (A : Matrix _ _ K) := (∀ i j, j ≤ i → A i j = 0) ∧ A.transpose * F + F * A = 0
    (∀ {A B}, P A → P B → P (A + B)) ∧ P 0 ∧ (∀ (c : K) {A}, P A → P (c • A)) ∧ ∀ {A B}, P A → P B →
      P (A * B - B * A) := by sorry
end SkewAux
section LanglandsNonIso
open Matrix
def soOddForm (K : Type u) [Field K] (n : ℕ) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K :=
  of fun i j => if i.1 + j.1 = 2 * n then 1 else 0
def spEvenForm (K : Type u) [Field K] (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
  of fun i j => if i.1 + j.1 = 2 * n - 1 then (if i.1 < n then 1 else -1) else 0
def isSoOddUpper {K : Type u} [Field K] {n : ℕ} (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) :
  Prop := (∀ i j, j ≤ i → A i j = 0) ∧ A.transpose * soOddForm K n + soOddForm K n * A = 0
def isSpEvenUpper {K : Type u} [Field K] {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) K) : Prop
  := (∀ i j, j ≤ i → A i j = 0) ∧ A.transpose * spEvenForm K n + spEvenForm K n * A = 0
def soOddNilradical (K : Type u) [Field K] (n : ℕ) : @LieSubalgebra K (Matrix (Fin (2 * n + 1)) (Fin
  (2 * n + 1)) K) _ ofAssociativeRing ofAssociativeAlgebra :=
  let h := dK (soOddForm K n)
  @LieSubalgebra.mk K _ _ ofAssociativeRing ofAssociativeAlgebra
    ⟨⟨⟨{A | isSoOddUpper A}, h.1⟩, h.2.1⟩, h.2.2.1⟩ h.2.2.2
def spEvenNilradical (K : Type u) [Field K] (n : ℕ) : @LieSubalgebra K (Matrix (Fin (2 * n)) (Fin (2
  * n)) K) _ ofAssociativeRing ofAssociativeAlgebra :=
  let h := dK (spEvenForm K n)
  @LieSubalgebra.mk K _ _ ofAssociativeRing ofAssociativeAlgebra
    ⟨⟨⟨{A | isSpEvenUpper A}, h.1⟩, h.2.1⟩, h.2.2.1⟩ h.2.2.2
instance instLieRingSoOdd (K : Type u) [Field K] (n : ℕ) : LieRing (soOddNilradical K n) :=
  @LieSubalgebra.lieRing K _ _ ofAssociativeRing ofAssociativeAlgebra _
instance instLieAlgebraSoOdd (K : Type u) [Field K] (n : ℕ) : LieAlgebra K (soOddNilradical K n) :=
  @LieSubalgebra.lieAlgebra K _ _ ofAssociativeRing ofAssociativeAlgebra _
instance instLieRingSpEven (K : Type u) [Field K] (n : ℕ) : LieRing (spEvenNilradical K n) :=
  @LieSubalgebra.lieRing K _ _ ofAssociativeRing ofAssociativeAlgebra _
instance instLieAlgebraSpEven (K : Type u) [Field K] (n : ℕ) : LieAlgebra K (spEvenNilradical K n)
  := @LieSubalgebra.lieAlgebra K _ _ ofAssociativeRing ofAssociativeAlgebra _
open scoped Classical in
theorem soOdd_spEven_nilradical_noniso (K : Type u) [Field K] (n : ℕ) (hn : 3 ≤ n) (h2 : (2 : K) ≠
  0) : finrank K (LieAlgebra.derivedSeries K (soOddNilradical K n) 2) = n ^ 2 - 3 * n + 1 ∧
  finrank K (LieAlgebra.derivedSeries K (spEvenNilradical K n) 2) = (n - 1) * (n - 2) ∧ ¬
  Nonempty (soOddNilradical K n ≃ₗ⁅K⁆ spEvenNilradical K n) := by sorry
end LanglandsNonIso
def PosPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}
instance instFintypePosPair (n : ℕ) : Fintype (PosPair n) := Subtype.fintype _
instance instLinearOrderPosPair (n : ℕ) : LinearOrder (PosPair n) := LinearOrder.lift' (fun p :
  PosPair n => toLex p.1) fun _ _ h => Subtype.ext (ofLex.injective h)
def mkPosPair {n : ℕ} (i j : Fin n) (h : i < j) : PosPair n := ⟨(i, j), h⟩
def strictUpperTriangular (K : Type u) [Field K] (n : ℕ) : @LieSubalgebra K (Matrix (Fin n) (Fin n)
  K) _ ofAssociativeRing ofAssociativeAlgebra :=
  let h := dK (0 : Matrix (Fin n) (Fin n) K)
  let z (A : Matrix (Fin n) (Fin n) K) : A.transpose * 0 + 0 * A = 0 :=
    (congrArg₂ (· + ·) (mul_zero _) (zero_mul _)).trans (add_zero 0)
  @LieSubalgebra.mk K _ _ ofAssociativeRing ofAssociativeAlgebra
    ⟨⟨⟨{A | ∀ i j : Fin n, j ≤ i → A i j = 0}, fun {_ _} a b => (h.1 ⟨a, z _⟩ ⟨b, z _⟩).1⟩,
      h.2.1.1⟩, fun c {_} a => (h.2.2.1 c ⟨a, z _⟩).1⟩ fun {_ _} a b =>
      (h.2.2.2 ⟨a, z _⟩ ⟨b, z _⟩).1
instance instLieRingSUT (K : Type u) [Field K] (n : ℕ) : LieRing (strictUpperTriangular K n) :=
  @LieSubalgebra.lieRing K _ _ ofAssociativeRing ofAssociativeAlgebra _
instance instLieAlgebraSUT (K : Type u) [Field K] (n : ℕ) : LieAlgebra K (strictUpperTriangular K n)
  := @LieSubalgebra.lieAlgebra K _ _ ofAssociativeRing ofAssociativeAlgebra _
instance instFinDimSUT (K : Type u) [Field K] (n : ℕ) : FiniteDimensional K (strictUpperTriangular K
  n) :=
  let _ : LieRing (Matrix (Fin n) (Fin n) K) := ofAssociativeRing
  let _ : LieAlgebra K (Matrix (Fin n) (Fin n) K) := ofAssociativeAlgebra; inferInstance
def permInvSet {n : ℕ} (π : Perm (Fin n)) : Finset (PosPair n) := univ.filter fun p => π p.1.2
  < π p.1.1
def IsPairBiconvex {n : ℕ} (S : Finset (PosPair n)) : Prop := (∀ i j k : Fin n, (hij : i < j) → (hjk
  : j < k) → mkPosPair i j hij ∈ S → mkPosPair j k hjk ∈ S → mkPosPair i k (lt_trans hij hjk) ∈ S) ∧
  (∀ i j k : Fin n, (hij : i < j) → (hjk : j < k) → mkPosPair i k (lt_trans hij hjk) ∈ S → mkPosPair
  i j hij ∈ S ∨ mkPosPair j k hjk ∈ S)
def tripleDefect {n : ℕ} (S : Finset (PosPair n)) : ℕ :=
  (univ.filter fun t : Fin n × Fin n × Fin n => if h : t.1 < t.2.1 ∧ t.2.1 < t.2.2 then
    (mkPosPair t.1 t.2.1 h.1 ∈ S ∧ mkPosPair t.2.1 t.2.2 h.2 ∈ S ∧ mkPosPair t.1 t.2.2 (lt_trans h.1
      h.2) ∉ S) ∨ (mkPosPair t.1 t.2.2 (lt_trans h.1 h.2) ∈ S ∧ mkPosPair t.1 t.2.1 h.1 ∉ S ∧
      mkPosPair t.2.1 t.2.2 h.2 ∉ S) else False).card
open scoped Classical in
theorem tripleDefect_le {n : ℕ} (S : Finset (PosPair n)) :
    tripleDefect S ≤ n * (n ^ 2 - 1) / 24 := by sorry
open scoped Classical in
theorem isPairBiconvex_iff_existsUnique_permInvSet {n : ℕ} (S : Finset (PosPair n)) : IsPairBiconvex
  S ↔ ∃! π : Perm (Fin n), permInvSet π = S := by sorry
def PermInversionAlgebra (K : Type u) [Field K] (n : ℕ) : Type u := Perm (Fin n) → K
instance instAddCommGroupPermInvAlg (K : Type u) [Field K] (n : ℕ) : AddCommGroup
  (PermInversionAlgebra K n) := Pi.addCommGroup
instance instModulePermInvAlg (K : Type u) [Field K] (n : ℕ) : Module K (PermInversionAlgebra K n)
  := Pi.module _ _ K
def permBasis (K : Type u) [Field K] {n : ℕ} (π : Perm (Fin n)) : PermInversionAlgebra K n :=
  spBasis K π
lemma fT {K : Type u} [Field K] {n : ℕ} (a b c : PermInversionAlgebra K n) : spMul K
  (@permInvSet n) (spMul K (@permInvSet n) a b) c = spMul K (@permInvSet n) a (spMul K (@permInvSet
  n) b c) := by sorry
lemma fU {K : Type u} [Field K] {n : ℕ} (a : PermInversionAlgebra K n) : spMul K
  (@permInvSet n) (permBasis K 1) a = a := by sorry
lemma fV {K : Type u} [Field K] {n : ℕ} (a : PermInversionAlgebra K n) : spMul K
  (@permInvSet n) a (permBasis K 1) = a := by sorry
noncomputable instance instRingPermInvAlg (K : Type u) [Field K] (n : ℕ) : Ring
  (PermInversionAlgebra K n) :=
  let M := spMul K (@permInvSet n)
  { (inferInstance : AddCommGroup (PermInversionAlgebra K n)) with
    mul := fun a b => M a b, one := permBasis K 1, one_mul := fU
    mul_one := fV, mul_assoc := fT, mul_zero := fun _ => map_zero _
    zero_mul := LinearMap.congr_fun (map_zero M), left_distrib := fun _ => map_add _
    right_distrib := fun a b => LinearMap.congr_fun (map_add M a b) }
noncomputable instance instAlgebraPermInvAlg (K : Type u) [Field K] (n : ℕ) :
    Algebra K (PermInversionAlgebra K n) := let M := spMul K (@permInvSet n); Algebra.ofModule'
  (fun r x => (LinearMap.congr_fun (M.map_smul r (spBasis K 1)) x).trans
    (congrArg (r • ·) (one_mul x)))
  fun r x => ((M x).map_smul r (spBasis K 1)).trans (congrArg (r • ·) (mul_one x))
def permInversionDeg (K : Type u) [Field K] (n p : ℕ) : Submodule K (PermInversionAlgebra K n) where
  carrier := {a | ∀ π, (permInvSet π).card ≠ p → a π = 0}
  add_mem' hx hy π h := add_zero (0 : K) ▸ congrArg₂ (· + ·) (hx π h) (hy π h)
  zero_mem' _ _ := rfl
  smul_mem' c {_} hx π h := mul_zero c ▸ congrArg (c * ·) (hx π h)
theorem permBasis_mul_eq {K : Type u} [Field K] {n : ℕ} (σ τ π : Perm (Fin n)) (hd : Disjoint
  (permInvSet σ) (permInvSet τ)) (hun : permInvSet σ ∪ permInvSet τ = permInvSet π) : permBasis K σ
  * permBasis K τ = (shuffleSign (permInvSet σ) (permInvSet τ) : K) • permBasis K π := by sorry
theorem permBasis_mul_eq_zero {K : Type u} [Field K] {n : ℕ} (σ τ : Perm (Fin n)) (h : ¬
  (Disjoint (permInvSet σ) (permInvSet τ) ∧ ∃ π, permInvSet σ ∪ permInvSet τ = permInvSet π)) :
  permBasis K σ * permBasis K τ = 0 := by sorry
theorem sln_cohomology_iso_permInversionAlgebra (K : Type u) [Field K] (n : ℕ) (hchar : ringChar K =
  0 ∨ n * (n ^ 2 - 1) / 24 < ringChar K) : Nonempty (GradedAlgEquiv K (permInversionDeg K n)
  (cohomologyDeg K (strictUpperTriangular K n))) := by sorry
open Relation
def IsIntervalPerm {r : ℕ} (σ : Perm (Fin r)) (a b : ℕ) : Prop := ∃ c : ℕ, ∀ i : Fin r, (a ≤
  i.1 ∧ i.1 < b) ↔ (c ≤ (σ i).1 ∧ (σ i).1 < c + (b - a))
def IsSimplePerm {r : ℕ} (σ : Perm (Fin r)) : Prop := 2 ≤ r ∧ ∀ a b : ℕ, a < b → b ≤ r →
  IsIntervalPerm σ a b → b - a = 1 ∨ b - a = r
noncomputable instance instDecidableIsSimplePerm {r : ℕ} (σ : Perm (Fin r)) : Decidable
  (IsSimplePerm σ) := Classical.propDecidable _
noncomputable def simplePermCount (r : ℕ) : ℕ := ((Finset.univ : Finset (Perm (Fin r))).filter
  IsSimplePerm).card
def permRev {r : ℕ} (σ : Perm (Fin r)) : Perm (Fin r) :=
  let f (k : Fin r) : Fin r :=
    ⟨r - 1 - k.1, (Nat.sub_le _ _).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt k.2) Nat.one_pos)⟩
  let g (k : Fin r) := Fin.ext (Nat.sub_sub_self (Nat.le_sub_one_of_lt k.2)); σ.trans ⟨f, f, g, g⟩
lemma dC (σ : Perm (Fin 2)) : IsSimplePerm σ := by sorry
theorem simplePermCount_three : simplePermCount 3 = 0 := by sorry
structure GenIndex (n : ℕ) where
  arity : ℕ
  cut : Fin (arity + 1) → Fin (n + 1)
  cut_strictMono : StrictMono cut
  quot : Perm (Fin arity)
  quot_simple : IsSimplePerm quot
  quot_ne_one : quot ≠ 1
lemma fk {n : ℕ} (g : GenIndex n) : g.arity < n + 1 := by sorry
lemma fb (n : ℕ) (lt : ∀ g : GenIndex n, g.arity < n + 1) : Injective fun g :
  GenIndex n => (⟨⟨g.arity, lt g⟩, g.cut, g.quot⟩ : Σ r : Fin (n + 1), (Fin (r.1 + 1) → Fin (n + 1))
  × Perm (Fin r.1)) := by sorry
lemma fc (n : ℕ) : Injective fun g : GenIndex n => toLex (g.arity, toLex
  (List.ofFn (fun i => (g.cut i).1), List.ofFn (fun i => (g.quot i).1))) := by sorry
instance instLinearOrderGenIndex (n : ℕ) : LinearOrder (GenIndex n) :=
  LinearOrder.lift' _ (fc n)
noncomputable instance instFintypeGenIndex (n : ℕ) : Fintype (GenIndex n) := .ofInjective _
  (fb n fk)
def genInvSet {n : ℕ} (g : GenIndex n) : Finset (PosPair n) := univ.filter fun p => ∃ a b : Fin
  g.arity, a < b ∧ g.quot b < g.quot a ∧ (g.cut a.castSucc).1 ≤ p.1.1.1 ∧ p.1.1.1 < (g.cut a.succ).1
  ∧ (g.cut b.castSucc).1 ≤ p.1.2.1 ∧ p.1.2.1 < (g.cut b.succ).1
def genDeg {n : ℕ} (g : GenIndex n) : ℕ := (genInvSet g).card
lemma fW {n : ℕ} {c₀ c₁ c₂ : Fin (n + 1)} (h1 : c₀ < c₁) (h2 : c₁ < c₂) :
    StrictMono ![c₀, c₁, c₂] := by sorry
def blockGen {n : ℕ} (c₀ c₁ c₂ : Fin (n + 1)) (h01 : c₀ < c₁) (h12 : c₁ < c₂) : GenIndex n := ⟨2,
  ![c₀, c₁, c₂], fW h01 h12, Equiv.swap 0 1, dC _, fun h => Fin.zero_ne_one
  ((Equiv.swap_apply_left 0 1).symm.trans (Equiv.congr_fun h 0)).symm⟩
lemma gf {n : ℕ} (g : GenIndex n) : IsSimplePerm (if 4 ≤ g.arity then permRev g.quot else
  g.quot) ∧ (if 4 ≤ g.arity then permRev g.quot else g.quot) ≠ 1 := by sorry
def genRev {n : ℕ} (g : GenIndex n) : GenIndex n :=
  ⟨g.arity, g.cut, g.cut_strictMono, if 4 ≤ g.arity then permRev g.quot else g.quot,
    (gf g).1, (gf g).2⟩
open scoped Classical in
theorem card_genIndex (n : ℕ) : Fintype.card (GenIndex n) = (n + 1).choose 3 + ∑ r ∈ Finset.Icc 4 n,
  simplePermCount r * (n + 1).choose (r + 1) := by sorry
end SectionP3
section
open Finset
lemma am {n : ℕ} (g : GenIndex n) : IsPairBiconvex (genInvSet g) := by sorry
noncomputable def genPerm {n : ℕ} (g : GenIndex n) : Perm (Fin n) :=
  ((isPairBiconvex_iff_existsUnique_permInvSet (genInvSet g)).mp (am g)).choose
def IsIndecompPerm {n : ℕ} (π : Perm (Fin n)) : Prop :=
  π ≠ 1 ∧ ∀ u v : Perm (Fin n), Disjoint (permInvSet u) (permInvSet v) →
    permInvSet u ∪ permInvSet v = permInvSet π → u = 1 ∨ v = 1
theorem isIndecompPerm_iff_existsUnique_genIndex {n : ℕ} (π : Perm (Fin n)) :
    IsIndecompPerm π ↔ ∃! g : GenIndex n, permInvSet π = genInvSet g := by sorry
end
section TypeAPresentation
open Finset Submodule
def gcommRel (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) :
    FreeAlgebra K ι → FreeAlgebra K ι → Prop := fun a b =>
  (∃ i j : ι, a = FreeAlgebra.ι K i * FreeAlgebra.ι K j ∧
    b = ((-1 : K) ^ (deg i * deg j)) • (FreeAlgebra.ι K j * FreeAlgebra.ι K i)) ∨
  (∃ i : ι, Odd (deg i) ∧ a = FreeAlgebra.ι K i * FreeAlgebra.ι K i ∧ b = 0)
def FreeGradedCommAlgebra (K : Type u) [Field K] (ι : Type*) (deg : ι → ℕ) :=
  RingQuot (gcommRel K deg)
instance instRingFGC (K : Type u) [Field K] (ι : Type*) (deg : ι → ℕ) :
    Ring (FreeGradedCommAlgebra K ι deg) := inferInstanceAs (Ring (RingQuot (gcommRel K deg)))
instance instAlgebraFGC (K : Type u) [Field K] (ι : Type*) (deg : ι → ℕ) :
    Algebra K (FreeGradedCommAlgebra K ι deg) :=
  inferInstanceAs (Algebra K (RingQuot (gcommRel K deg)))
def fgcGen (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) (i : ι) :
    FreeGradedCommAlgebra K ι deg := mkAlgHom K (gcommRel K deg) (FreeAlgebra.ι K i)
def fgcDeg (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) (p : ℕ) :
    Submodule K (FreeGradedCommAlgebra K ι deg) :=
  span K {x | ∃ l : List ι, (l.map deg).sum = p ∧ x = (l.map (fgcGen K deg)).prod}
def fgcWord (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) (k : ℕ) :
    Submodule K (FreeGradedCommAlgebra K ι deg) :=
  span K {x | ∃ l : List ι, l.length = k ∧ x = (l.map (fgcGen K deg)).prod}
def fgcAugIdeal (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) :
    Ideal (FreeGradedCommAlgebra K ι deg) := Ideal.span (Set.range (fgcGen K deg))
lemma gy {K : Type u} [Field K] {ι : Type*} (deg : ι → ℕ) {A : Type*} [Ring A]
    [Algebra K A] (f : ι → A) (hc : ∀ i j, f i * f j = ((-1 : K) ^ (deg i * deg j)) • (f j * f i))
    (c : ∀ i, Odd (deg i) → f i * f i = 0) {a b} (h : gcommRel K deg a b) :
    FreeAlgebra.lift K f a = FreeAlgebra.lift K f b := by sorry
noncomputable def fgcLift {K : Type u} [Field K] {ι : Type*} (deg : ι → ℕ) {A : Type*} [Ring A]
    [Algebra K A] (f : ι → A)
    (hcomm : ∀ i j, f i * f j = ((-1 : K) ^ (deg i * deg j)) • (f j * f i))
    (hodd : ∀ i, Odd (deg i) → f i * f i = 0) : FreeGradedCommAlgebra K ι deg →ₐ[K] A :=
  liftAlgHom K ⟨FreeAlgebra.lift K f, fun {_ _} => gy deg f hcomm hodd⟩
def blockChainStep {n : ℕ} (g : GenIndex n) (t : Fin (g.arity - 1)) : GenIndex n :=
  have h : t.1 + 1 < g.arity := Nat.add_lt_of_lt_sub t.2
  blockGen (g.cut ⟨t.1, Nat.lt_trans (lt_succ_self _) (Nat.lt_succ_of_lt h)⟩)
    (g.cut ⟨t.1 + 1, Nat.lt_succ_of_lt h⟩) (g.cut (last g.arity))
    (g.cut_strictMono (mk_lt_mk.mpr (lt_succ_self t.1)))
    (g.cut_strictMono (mk_lt_mk.mpr h))
def blockChainProd (K : Type u) [Field K] {n : ℕ} (g : GenIndex n) :
    FreeGradedCommAlgebra K (GenIndex n) genDeg :=
  ((finRange (g.arity - 1)).map fun t => fgcGen K genDeg (blockChainStep g t)).prod
def r3Sign {n : ℕ} (g : GenIndex n) : ℤ := shuffleSign (genInvSet g) (genInvSet (genRev g))
def relR1 (K : Type u) [Field K] (n : ℕ) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ g₁ g₂ : GenIndex n, (g₁ < g₂ ∨ (g₁ = g₂ ∧ Even (genDeg g₁))) ∧
    ¬ (Disjoint (genInvSet g₁) (genInvSet g₂) ∧ IsPairBiconvex (genInvSet g₁ ∪ genInvSet g₂)) ∧
    x = fgcGen K genDeg g₁ * fgcGen K genDeg g₂}
def relR2 (K : Type u) [Field K] (n : ℕ) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ (c₀ c₁ c₂ c₃ : Fin (n + 1)) (h01 : c₀ < c₁) (h12 : c₁ < c₂) (h23 : c₂ < c₃),
    x = fgcGen K genDeg (blockGen c₀ c₁ c₂ h01 h12) *
          fgcGen K genDeg (blockGen c₀ c₂ c₃ (lt_trans h01 h12) h23) -
        ((-1 : K) ^ ((c₁.1 - c₀.1).choose 2 * (c₂.1 - c₁.1) * (c₃.1 - c₂.1))) •
          (fgcGen K genDeg (blockGen c₀ c₁ c₃ h01 (lt_trans h12 h23)) *
            fgcGen K genDeg (blockGen c₁ c₂ c₃ h12 h23))}
def relR3 (K : Type u) [Field K] (n : ℕ) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ g : GenIndex n, 4 ≤ g.arity ∧ g < genRev g ∧
    x = fgcGen K genDeg g * fgcGen K genDeg (genRev g) - (r3Sign g : K) • blockChainProd K g}
def DefiningRel (K : Type u) [Field K] (n : ℕ) :
    Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) := relR1 K n ∪ relR2 K n ∪ relR3 K n
def relIdeal (K : Type u) [Field K] (n : ℕ) :
    Ideal (FreeGradedCommAlgebra K (GenIndex n) genDeg) := Ideal.span (DefiningRel K n)
instance instIsTwoSidedRelIdeal (K : Type u) [Field K] (n : ℕ) : (relIdeal K n).IsTwoSided :=
  by sorry
def PresentedAlgebra (K : Type u) [Field K] (n : ℕ) :=
  FreeGradedCommAlgebra K (GenIndex n) genDeg ⧸ relIdeal K n
instance instRingPres (K : Type u) [Field K] (n : ℕ) : Ring (PresentedAlgebra K n) :=
  Ideal.Quotient.ring _
instance instAlgebraPres (K : Type u) [Field K] (n : ℕ) : Algebra K (PresentedAlgebra K n) :=
  Ideal.Quotient.algebra K
instance instModulePres (K : Type u) [Field K] (n : ℕ) : Module K (PresentedAlgebra K n) :=
  Algebra.toModule
def presGen (K : Type u) [Field K] {n : ℕ} (g : GenIndex n) : PresentedAlgebra K n :=
  mkₐ K (relIdeal K n) (fgcGen K genDeg g)
def presentedDeg (K : Type u) [Field K] (n p : ℕ) : Submodule K (PresentedAlgebra K n) :=
  map (mkₐ K (relIdeal K n)).toLinearMap (fgcDeg K (@genDeg n) p)
theorem presentedAlgebra_iso_permInversionAlgebra (K : Type u) [Field K] (n : ℕ) :
    Nonempty (GradedAlgEquiv K (presentedDeg K n) (permInversionDeg K n)) := by sorry
theorem mathoverflow_390465 (K : Type u) [Field K] (n : ℕ) (_hn : 2 ≤ n)
    (hchar : ringChar K = 0 ∨ n * (n ^ 2 - 1) / 24 < ringChar K) :
    Nonempty (GradedAlgEquiv K (presentedDeg K n)
      (cohomologyDeg K (strictUpperTriangular K n))) := by sorry
theorem mathoverflow_390465_charZero (K : Type u) [Field K] [CharZero K] (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (GradedAlgEquiv K (presentedDeg K n)
      (cohomologyDeg K (strictUpperTriangular K n))) := by sorry
end TypeAPresentation
section CubicPresentation
open Submodule
def oscFun (r i : ℕ) : ℕ :=
  if i = 0 then 1 else if i % 2 = 0 then i - 2 else if i + 2 < r then i + 2
  else if i + 2 = r then r - 1 else r - 2
def oscInv (r j : ℕ) : ℕ :=
  if j = 1 then 0 else if j + 1 = r ∧ r % 2 = 1 then r - 2
  else if j + 2 = r ∧ r % 2 = 0 then r - 1 else if j % 2 = 0 then j + 2 else j - 2
lemma gW {r : ℕ} (hr : 4 ≤ r) (i : Fin r) : oscFun r i.1 < r := by sorry
lemma e9 {r : ℕ} (hr : 4 ≤ r) (j : Fin r) : oscInv r j.1 < r := by sorry
lemma fX {r : ℕ} (hr : 4 ≤ r) (i : Fin r) : oscInv r (oscFun r i.1) = i.1 := by sorry
lemma eA {r : ℕ} (hr : 4 ≤ r) (j : Fin r) : oscFun r (oscInv r j.1) = j.1 := by sorry
def oscSimple {r : ℕ} (hr : 4 ≤ r) : Perm (Fin r) :=
  ⟨fun i => ⟨oscFun r i.1, gW hr i⟩, fun j => ⟨oscInv r j.1, e9 hr j⟩,
   fun i => Fin.ext (fX hr i), fun j => Fin.ext (eA hr j)⟩
lemma c5 {r : ℕ} (hr : 4 ≤ r) : IsSimplePerm (oscSimple hr) := by sorry
def oscGen {n r : ℕ} (hr : 4 ≤ r) (c : Fin (r + 1) → Fin (n + 1)) (hc : StrictMono c) :
    GenIndex n :=
  ⟨r, c, hc, oscSimple hr, c5 hr, fun h => Nat.one_ne_zero
    (congrArg (fun σ : Perm (Fin r) => (σ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) hr⟩).1) h)⟩
def relR3a (K : Type u) [Field K] (n : ℕ) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ (g : GenIndex n) (hr : 4 ≤ g.arity), let o := oscGen hr g.cut g.cut_strictMono
    g < genRev g ∧ g ≠ o ∧
    x = fgcGen K genDeg g * fgcGen K genDeg (genRev g) -
        ((r3Sign g * r3Sign o : ℤ) : K) • (fgcGen K genDeg o * fgcGen K genDeg (genRev o))}
def relR3b (K : Type u) [Field K] (n : ℕ) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ (c : Fin 5 → Fin (n + 1)) (hc : StrictMono c), let o := oscGen (le_refl 4) c hc
    x = fgcGen K genDeg o * fgcGen K genDeg (genRev o) -
        (r3Sign o : K) • (fgcGen K genDeg (blockChainStep o ⟨0, Nat.zero_lt_succ 2⟩) *
          fgcGen K genDeg (blockChainStep o ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) *
          fgcGen K genDeg (blockChainStep o ⟨2, lt_succ_self 2⟩))} ∪
  {x | ∃ (m : ℕ) (c : Fin (m + 6) → Fin (n + 1)) (hc : StrictMono c),
    let o := oscGen (Nat.le_add_left 4 (m + 1)) c hc
    let o' := oscGen (Nat.le_add_left 4 m) (fun i => c i.succ) (hc.comp Fin.strictMono_succ)
    x = fgcGen K genDeg o * fgcGen K genDeg (genRev o) - ((r3Sign o * r3Sign o' : ℤ) : K) •
          (fgcGen K genDeg (blockChainStep o ⟨0, Nat.zero_lt_succ (m + 3)⟩) *
            (fgcGen K genDeg o' * fgcGen K genDeg (genRev o')))}
def CubicDefiningRel (K : Type u) [Field K] (n : ℕ) :
    Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  relR1 K n ∪ relR2 K n ∪ relR3a K n ∪ relR3b K n
def cubicRelIdeal (K : Type u) [Field K] (n : ℕ) :
    Ideal (FreeGradedCommAlgebra K (GenIndex n) genDeg) := Ideal.span (CubicDefiningRel K n)
theorem cubicRelIdeal_eq_relIdeal (K : Type u) [Field K] (n : ℕ) :
    cubicRelIdeal K n = relIdeal K n := by sorry
instance instCubicRelIdealTwoSided (K : Type u) [Field K] (n : ℕ) :
    (cubicRelIdeal K n).IsTwoSided := (cubicRelIdeal_eq_relIdeal K n).symm ▸ inferInstance
abbrev CubicPresentedAlgebra (K : Type u) [Field K] (n : ℕ) :=
  FreeGradedCommAlgebra K (GenIndex n) genDeg ⧸ cubicRelIdeal K n
def cubicPresentedDeg (K : Type u) [Field K] (n p : ℕ) : Submodule K (CubicPresentedAlgebra K n) :=
  map (mkₐ K (cubicRelIdeal K n)).toLinearMap (fgcDeg K (@genDeg n) p)
theorem sln_cubic_minimal_presentation (K : Type u) [Field K] (n : ℕ) (hn : 2 ≤ n)
    (hchar : ringChar K = 0 ∨ n * (n ^ 2 - 1) / 24 < ringChar K) :
    (∀ x ∈ relR1 K n ∪ relR2 K n ∪ relR3a K n, x ∈ fgcWord K (@genDeg n) 2) ∧
    (∀ x ∈ relR3b K n, x ∈ fgcWord K (@genDeg n) 2 ⊔ fgcWord K (@genDeg n) 3) ∧
    cubicRelIdeal K n = relIdeal K n ∧
    Nonempty (GradedAlgEquiv K (cubicPresentedDeg K n)
      (cohomologyDeg K (strictUpperTriangular K n))) := by sorry
end CubicPresentation
section MinimalityAndDichotomy
open Finset Submodule
def permInversionAugIdeal (K : Type u) [Field K] (n : ℕ) :
    Submodule K (PermInversionAlgebra K n) where
  carrier := {a | a 1 = 0}
  add_mem' {_ _} ha hb := (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
  zero_mem' := rfl
  smul_mem' c {_} ha := (congrArg (c * ·) ha).trans (mul_zero c)
noncomputable def cohomologyAugSubspace (K : Type u) [Field K] (L : Type v) [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] : Submodule K (CohomologyAlgebra K L) :=
  ⨆ p ∈ {q : ℕ | 1 ≤ q}, cohomologyDeg K L p
def maxGenDegVal (n : ℕ) : ℕ :=
  if n < 2 then 0 else if n = 2 then 1 else if n = 3 then 2
  else if n = 4 then 4 else (n - 1).choose 2
theorem sln_minHomogGenCard (K : Type u) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (GenIndex n) =
      (n + 1).choose 3 + ∑ r ∈ Finset.Icc 4 n, simplePermCount r * (n + 1).choose (r + 1) ∧
    (∀ G : Finset (PermInversionAlgebra K n),
      (↑G : Set (PermInversionAlgebra K n)) ⊆ (permInversionAugIdeal K n : Set _) →
      adjoin K (↑G : Set (PermInversionAlgebra K n)) = ⊤ →
      Fintype.card (GenIndex n) ≤ G.card) ∧
    (∃ G : Finset (PermInversionAlgebra K n),
      (↑G : Set (PermInversionAlgebra K n)) ⊆ (permInversionAugIdeal K n : Set _) ∧
      adjoin K (↑G : Set (PermInversionAlgebra K n)) = ⊤ ∧
      G.card = Fintype.card (GenIndex n)) ∧
    (∀ g : GenIndex n, 1 ≤ genDeg g ∧ genDeg g ≤ maxGenDegVal n) ∧
    (∃ g : GenIndex n, genDeg g = maxGenDegVal n) := by sorry
open scoped Classical in
theorem sln_definingRel_minimal (K : Type u) [Field K] (n : ℕ) (_hn : 2 ≤ n) :
    (DefiningRel K n).Finite ∧
    (relR2 K n).ncard = (n + 1).choose 4 ∧
    (relR3 K n).ncard = ∑ r ∈ Finset.Icc 4 n, (simplePermCount r / 2) * (n + 1).choose (r + 1) ∧
    (relR3b K n).ncard = 2 ^ (n + 1) - ∑ j ∈ Finset.range 5, (n + 1).choose j ∧
    (DefiningRel K n).ncard = (relR1 K n).ncard + (relR2 K n).ncard + (relR3 K n).ncard ∧
    (∀ R : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg),
      R.Finite → R ⊆ (↑(relIdeal K n) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg)) →
      Ideal.span R = relIdeal K n → (DefiningRel K n).ncard ≤ R.ncard) ∧
    (∀ R : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg),
      R ⊂ DefiningRel K n → Ideal.span R ≠ relIdeal K n) ∧
    (∀ R : Finset (FreeGradedCommAlgebra K (GenIndex n) genDeg),
      (R : Set _) ⊆ (↑(relIdeal K n) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg)) →
      (↑(relIdeal K n) : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg)) ⊆ {z | mkAlgHom K
          (fun x y : FreeGradedCommAlgebra K (GenIndex n) genDeg =>
            x ∈ (R : Set _) ∧ y = 0) z = 0} →
      (DefiningRel K n).ncard ≤ R.card) := by sorry
def IsMinQuadraticGradedComm (K : Type u) [Field K] {A : Type u} [Ring A] [Algebra K A]
    (Adeg : ℕ → Submodule K A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (deg : ι → ℕ) (R : Set (FreeGradedCommAlgebra K ι deg))
    (e : GradedAlgEquiv K (fun p => map
      (mkAlgHom K (fun x y => x ∈ R ∧ y = 0)).toLinearMap (fgcDeg K deg p)) Adeg),
    (∀ i, 1 ≤ deg i) ∧ R ⊆ (fgcWord K deg 2 : Set _) ∧
    let Aplus : Submodule K A := ⨆ p ∈ {q : ℕ | 1 ≤ q}, Adeg p
    let Asq : Submodule K A := span K {z | ∃ x ∈ Aplus, ∃ y ∈ Aplus, z = x * y}
    LinearIndependent K fun i : ι =>
      Asq.mkQ (e.toAlgEquiv (mkAlgHom K (fun x y => x ∈ R ∧ y = 0) (fgcGen K deg i)))
theorem sln_isQuadratic_iff (K : Type u) [Field K] (n : ℕ) (_hn : 2 ≤ n)
    (hchar : ringChar K = 0 ∨ n * (n ^ 2 - 1) / 24 < ringChar K) :
    IsMinQuadraticGradedComm K (cohomologyDeg K (strictUpperTriangular K n)) ↔ n ≤ 3 := by sorry
open scoped Classical in
theorem sln_degOne_subalgebra_finrank_fib (K : Type u) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    finrank K
      (adjoin K (permInversionDeg K n 1 : Set (PermInversionAlgebra K n))) =
    Nat.fib (n + 1) := by sorry
theorem sln_lowRank_presentations (K : Type u) [Field K] :
    simplePermCount 3 = 0 ∧
    simplePermCount 4 = 2 ∧
    Fintype.card (GenIndex 2) = 1 ∧
    Fintype.card (GenIndex 3) = 4 ∧
    Fintype.card (GenIndex 4) = 12 ∧
    (relR2 K 3).ncard = 1 ∧ (relR3 K 3).ncard = 0 ∧
    (relR2 K 4).ncard = 5 ∧ (relR3 K 4).ncard = 1 ∧ (relR3b K 4).ncard = 1 ∧
    maxGenDegVal 2 = 1 ∧ maxGenDegVal 3 = 2 ∧ maxGenDegVal 4 = 4 ∧ maxGenDegVal 5 = 6 := by sorry
end MinimalityAndDichotomy
end Mathoverflow390465

end
