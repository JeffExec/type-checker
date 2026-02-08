# Type Checker Implementations

Practical implementations of type systems from PLT.

## Contents

1. **Simple Type Checker** (`src/stlc.ts`)
   - Simply Typed Lambda Calculus
   - Explicit type annotations
   - Basic type checking

2. **Type Inference** (`src/hindley-milner.ts`)
   - Algorithm W
   - Hindley-Milner type inference
   - Let-polymorphism

## Running

```bash
# Install dependencies
npm install

# Run STLC type checker
npx ts-node src/stlc.ts

# Run Hindley-Milner inference
npx ts-node src/hindley-milner.ts

# Run tests
npm test
```

## Language Syntax

### STLC (Explicit Types)
```
x                    -- variable
λx:τ. e              -- lambda with type annotation
e₁ e₂                -- application

τ ::= Int | Bool | τ₁ → τ₂
```

### HM (Inferred Types)
```
x                    -- variable
λx. e                -- lambda (type inferred)
e₁ e₂                -- application
let x = e₁ in e₂     -- let binding (enables polymorphism)
```

## Examples

### STLC
```typescript
// Identity function
check("λx:Int. x", "Int → Int")

// Composition
check("λf:Int→Int. λg:Int→Int. λx:Int. f (g x)", 
      "(Int→Int) → (Int→Int) → Int → Int")
```

### Hindley-Milner
```typescript
// Identity (polymorphic)
infer("λx. x")  // ∀α. α → α

// Let-polymorphism
infer("let id = λx. x in (id 1, id true)")  // (Int, Bool)
```

## Learning Path

1. Start with `src/stlc.ts` — straightforward type checking
2. Move to `src/hindley-milner.ts` — adds inference complexity
3. Study the unification algorithm
4. Understand generalization vs instantiation
