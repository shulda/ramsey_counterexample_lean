import TwoTrees.Amalgam
import Mathlib.ModelTheory.Fraisse

open FirstOrder
namespace TwoTrees
universe u v
inductive Sym : ℕ → Type
  | unary : Sym 1
  | compare : Sym 4

def Lang : Language := ⟨fun _ => Empty, Sym⟩
instance : Lang.IsRelational := fun _ => ⟨fun e => e.elim⟩
instance : Countable (Σ n, Lang.Functions n) := by
  have : IsEmpty (Σ n, Lang.Functions n) := ⟨fun e => e.2.elim⟩
  infer_instance

variable {V : Type u} {W : Type v}

@[instance_reducible] def encode (A : Rel V) : Lang.Structure V where
  funMap f := f.elim
  RelMap r x := match r with
    | .unary => A.red (x 0)
    | .compare => A.cmp (x 0) (x 1) (x 2) (x 3)

def decode (V : Type u) [Lang.Structure V] : Rel V where
  red a := Language.Structure.RelMap (L := Lang) Sym.unary (fun _ => a)
  cmp a b c d := Language.Structure.RelMap (L := Lang) Sym.compare ![a,b,c,d]

@[simp] theorem decode_encode (A : Rel V) : @decode V (encode A) = A := by
  cases A
  rfl

theorem encode_decode [s : Lang.Structure V] : encode (decode V) = s := by
  apply Language.Structure.ext
  · funext n f
    exact f.elim
  · funext n r x
    cases r with
    | unary =>
      change Language.Structure.RelMap (L := Lang) Sym.unary (fun _ => x 0) = _
      congr 1
      funext i
      fin_cases i
      rfl
    | compare =>
      change Language.Structure.RelMap (L := Lang) Sym.compare ![x 0,x 1,x 2,x 3] = _
      congr 1
      funext i
      fin_cases i <;> rfl

def toFO {A : Rel V} {B : Rel W} (f : Emb A B) :
    @Language.Embedding Lang V W (encode A) (encode B) := by
  letI : Lang.Structure V := encode A
  letI : Lang.Structure W := encode B
  exact {
    toEmbedding := f.toEmbedding
    map_fun' x := x.elim
    map_rel' r x := by
      cases r with
      | unary => exact f.red_iff _
      | compare => exact f.cmp_iff _ _ _ _ }

def ofFO [Lang.Structure V] [Lang.Structure W] (f : V ↪[Lang] W) :
    Emb (decode V) (decode W) where
  toEmbedding := f.toEmbedding
  red_iff a := f.map_rel' Sym.unary (fun _ => a)
  cmp_iff a b c d := by
    have := f.map_rel' Sym.compare ![a,b,c,d]
    have eq : f.toFun ∘ ![a,b,c,d] = ![f a,f b,f c,f d] := by
      funext i
      fin_cases i <;> rfl
    rw [eq] at this
    exact this

def toFODecoded [sV : Lang.Structure V] [sW : Lang.Structure W]
    (f : Emb (decode V) (decode W)) : V ↪[Lang] W where
  toEmbedding := f.toEmbedding
  map_fun' x := x.elim
  map_rel' r x := by
    cases r with
    | unary =>
      have eq : x = fun _ => x 0 := by
        funext i; fin_cases i; rfl
      conv_lhs => rw [eq]
      conv_rhs => rw [eq]
      exact f.red_iff (x 0)
    | compare =>
      have eq : x = ![x 0,x 1,x 2,x 3] := by
        funext i; fin_cases i <;> rfl
      have eq' : f.toFun ∘ x = ![f (x 0),f (x 1),f (x 2),f (x 3)] := by
        funext i; fin_cases i <;> rfl
      rw [eq']
      conv_rhs => rw [eq]
      exact f.cmp_iff (x 0) (x 1) (x 2) (x 3)

@[simp] theorem toFODecoded_apply [sV : Lang.Structure V] [sW : Lang.Structure W]
    (f : Emb (decode V) (decode W)) (a : V) : toFODecoded f a = f a := rfl

@[simp] theorem ofFO_toFODecoded [Lang.Structure V] [Lang.Structure W]
    (f : Emb (decode V) (decode W)) : ofFO (toFODecoded f) = f :=
  Emb.ext (fun _ => rfl)

@[simp] theorem toFODecoded_ofFO [Lang.Structure V] [Lang.Structure W]
    (f : V ↪[Lang] W) : toFODecoded (ofFO f) = f :=
  Language.Embedding.ext (fun _ => rfl)

abbrev Limit := Leaf ℚ
instance : Lang.Structure Limit := encode (tree ℚ)
instance : Countable Limit := inferInstanceAs (Countable (Side × Finset ℚ))
instance : Infinite Limit := Infinite.of_injective (fun q : ℚ => (Side.red,({q} : Finset ℚ)))
  (by intro a b h; exact Finset.singleton_inj.mp (congrArg Prod.snd h))

def KLang : Set (CategoryTheory.Bundled Lang.Structure) :=
  {M | Finite M ∧ Good (decode M)}

theorem age_eq : Lang.age Limit = KLang := by
  ext M
  constructor
  · rintro ⟨hfg,⟨f⟩⟩
    exact ⟨hfg.finite,(goodTree ℚ).of_emb (by simpa only [decode_encode] using ofFO f)⟩
  · rintro ⟨hfin,hg⟩
    let : Finite M := hfin
    obtain ⟨h⟩ := finiteLevelsIntoRat hg
    obtain ⟨f,_⟩ := embedWithLevels hg h
    have f' : Emb (decode M) (decode Limit) := by simpa only [decode_encode] using f
    exact ⟨Language.Structure.FG.of_finite,⟨toFODecoded f'⟩⟩

end TwoTrees
