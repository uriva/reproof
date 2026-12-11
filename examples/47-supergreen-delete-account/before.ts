// Hermetic kernel for the supergreen deleteUserAccount LOC rewrite
// (uriva/supergreen, src/deleteUserAccount.ts). Seven per-platform
// cleanup functions (whatsapp, telegram, fb, linkedin, instagram,
// reddit, twitter accounts) each loop over queried accounts with the
// same skeleton: isAdmin = admins.some(isSameEmail(email)); if admin
// and no other admins remain, push the platform's delete ops (after
// platform pre-delete side effects) and delete the account; else if
// admin and a userId exists, unlink the user from admins (plus, when
// also billing, unlink billing and update/disable); else if billing
// and userId, unlink billing and update/disable. Ops accumulate in
// one array transacted in chunks of 200 at the end. This kernel
// fixes the first two accounts (a0, a1) with TxSteps abstracted as
// Int ops: predicates, op builders, concatenation (`cat`), and the
// empty op list (`init`) are universally quantified; `hasUser`
// models the truthiness of userId. The `before` body is that
// skeleton's branch structure written out per account.
export function cleanupTwo(
  a0: number,
  a1: number,
  hasUser: boolean,
  isAdmin: (a: number) => boolean,
  otherEmpty: (a: number) => boolean,
  isBilling: (a: number) => boolean,
  deleteOpsOf: (a: number) => number[],
  unlinkAdminOp: (a: number) => number,
  unlinkBillingOps: (a: number) => number[],
  cat: (x: number[], y: number[]) => number[],
  init: number[],
): number[] {
  const ops0 = isAdmin(a0)
    ? otherEmpty(a0)
      ? deleteOpsOf(a0)
      : hasUser
        ? isBilling(a0)
          ? cat([unlinkAdminOp(a0)], unlinkBillingOps(a0))
          : [unlinkAdminOp(a0)]
        : init
    : isBilling(a0) && hasUser
      ? unlinkBillingOps(a0)
      : init;
  const ops1 = isAdmin(a1)
    ? otherEmpty(a1)
      ? deleteOpsOf(a1)
      : hasUser
        ? isBilling(a1)
          ? cat([unlinkAdminOp(a1)], unlinkBillingOps(a1))
          : [unlinkAdminOp(a1)]
        : init
    : isBilling(a1) && hasUser
      ? unlinkBillingOps(a1)
      : init;
  return cat(ops0, ops1);
}
