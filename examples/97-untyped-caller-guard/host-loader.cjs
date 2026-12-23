// Untyped CommonJS caller that dynamically imports the compiled module
// and still instantiates the removed class export.
async function loadPolicy(moduleUrl) {
  const { SlugPolicy } = await import(moduleUrl);
  return new SlugPolicy();
}

module.exports = { loadPolicy };
